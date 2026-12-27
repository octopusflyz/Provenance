"""Monotone dataflow framework and analyses on PAL CFGs.

Implements a reusable worklist solver plus five classic analyses
(direction x may/must x abstract domain) and an interval abstract
interpretation with widening and narrowing:

  * Sign analysis          (forward, may, sign lattice)
  * Reaching definitions   (forward, may, powerset of definitions)
  * Available expressions  (forward, must, powerset of expressions)
  * Live variables         (backward, may, powerset of variables)
  * Very busy expressions  (backward, must, powerset of expressions)
  * Interval analysis      (forward, may, [lo, hi] with widen/narrow)
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Callable, Generic, Iterable, TypeVar

from .ir import CFG, Instr

T = TypeVar("T")

NEG_INF = -math.inf
POS_INF = math.inf


# ---------------------------------------------------------------------------
# Generic monotone worklist solver
# ---------------------------------------------------------------------------

def worklist(cfg: CFG, *, direction: str, join: Callable[[list[T]], T],
             transfer: Callable[[str, T], T], init: dict[str, T],
             equal: Callable[[T, T], bool] = lambda a, b: a == b
             ) -> tuple[dict[str, T], dict[str, T], int]:
    """Iterate IN[v] = sqcup OUT[pred], OUT[v] = f_v(IN[v]) until fixed point.

    ``direction`` is ``"forward"`` or ``"backward"``; ``join`` must be monotone
    and the abstract domain must have finite height (or use widening). Returns
    ``(IN, OUT, iterations)``.
    """
    names = list(cfg.blocks)
    IN = dict(init)
    OUT = dict(init)
        # Seed the worklist in RPO (or reverse RPO) to speed up convergence
    work = list(names) if direction == "forward" else list(reversed(names))
    in_queue = set(work)
    iterations = 0
    while work:
        v = work.pop(0)
        in_queue.discard(v)
        if direction == "forward":
            sources = cfg.blocks[v].preds
            target = "succs"
        else:
            sources = [s for s, _ in cfg.blocks[v].succs]
            target = "preds"
                # IN[v] = ⊔ OUT[pred]; use the initial value when no predecessors exist
        inp = join([OUT[p] for p in sources]) if sources else init[v]
        IN[v] = inp
        new_out = transfer(v, inp)
                # Propagate to successors only when OUT changes (monotone fixed point)
        if not equal(new_out, OUT[v]):
            OUT[v] = new_out
            for succ in (getattr(cfg.blocks[v], target)):
                nxt = succ[0] if isinstance(succ, tuple) else succ
                if nxt not in in_queue:
                    work.append(nxt)
                    in_queue.add(nxt)
        iterations += 1
    return IN, OUT, iterations


# ---------------------------------------------------------------------------
# Sign lattice: bottom < {neg, zero, pos} < top
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Sign:
    value: str  # "bot", "neg", "zero", "pos", "top"

    def __str__(self) -> str:
        return {"bot": "⊥", "neg": "-", "zero": "0", "pos": "+", "top": "⊤"}[self.value]

    @staticmethod
    def join(a: "Sign", b: "Sign") -> "Sign":
        if a.value == "bot":
            return b
        if b.value == "bot":
            return a
        if a == b:
            return a
        return Sign("top")

    @staticmethod
    def of_int(n: int) -> "Sign":
        return Sign("zero" if n == 0 else ("pos" if n > 0 else "neg"))


def sign_mul(a: Sign, b: Sign) -> Sign:
    if a.value == "bot" or b.value == "bot":
        return Sign("bot")
    if a.value == "zero" or b.value == "zero":
        return Sign("zero")
    if a.value == "top" or b.value == "top":
        return Sign("top")
    return Sign("pos" if a.value == b.value else "neg")


def sign_add(a: Sign, b: Sign) -> Sign:
    if a.value == "bot" or b.value == "bot":
        return Sign("bot")
    if a.value in ("zero", "top") and b.value in ("zero", "top"):
        return Sign(a.value)
    if a.value != "top" and b.value != "top" and a.value != b.value:
        return Sign("top")
    if a.value == "top" or b.value == "top":
        return Sign("top")
    return a


def sign_neg(a: Sign) -> Sign:
    if a.value == "pos":
        return Sign("neg")
    if a.value == "neg":
        return Sign("pos")
    return a


class SignAnalysis:
    """Forward may analysis over the sign semi-lattice."""

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.vars = sorted(all_vars(cfg))
        self.bottom = {v: Sign("bot") for v in self.vars}

    def join(self, states: list[dict[str, Sign]]) -> dict[str, Sign]:
        if not states:
            return dict(self.bottom)
        out: dict[str, Sign] = {}
        for v in self.vars:
            acc = Sign("bot")
            for s in states:
                acc = Sign.join(acc, s.get(v, Sign("bot")))
            out[v] = acc
        return out

    @staticmethod
    def refine(state: dict[str, Sign], cond_var: str, truth: bool) -> dict[str, Sign]:
        """Narrow the sign of a boolean condition variable on a branch edge."""
        s = dict(state)
        cur = s.get(cond_var, Sign("top"))
                # Refine the sign of the condition variable on each outgoing branch edge
        s[cond_var] = Sign.join(cur, Sign("pos" if truth else "zero"))
        return s

    def eval(self, ins: Instr, state: dict[str, Sign]) -> dict[str, Sign]:
        s = dict(state)
        op, dst, a1, a2 = ins.op, ins.result, ins.arg1, ins.arg2
        get = lambda x: s.get(x, Sign("bot")) if isinstance(x, str) else (
            Sign.of_int(x) if isinstance(x, int) else Sign("top"))
        if op == "const":
            s[dst] = Sign.of_int(int(a1))
        elif dst is None or dst not in s:
            pass
        elif op == "assign":
            s[dst] = get(a1)
        elif op in ("param", "input", "new", "field_load", "array_load", "call"):
            s[dst] = Sign("top")
        elif op == "+":
            s[dst] = sign_add(get(a1), get(a2))
        elif op == "-":
            s[dst] = sign_add(get(a1), sign_neg(get(a2)))
        elif op == "*":
            s[dst] = sign_mul(get(a1), get(a2))
        elif op in ("/", "%"):
            s[dst] = Sign("top")
        elif op == "neg":
            s[dst] = sign_neg(get(a1))
        elif op in ("not", "==", "!=", "<", "<=", ">", ">=", "&&", "||"):
            s[dst] = Sign("top")
        return s

    def transfer(self, bname: str, state: dict[str, Sign]) -> dict[str, Sign]:
        s = dict(state)
        for ins in self.cfg.blocks[bname].instrs:
            s = self.eval(ins, s)
        return s

    def edge_out(self, bname: str, state: dict[str, Sign]
                 ) -> dict[tuple[str, str], dict[str, Sign]]:
        """Block OUT per outgoing edge, refining boolean conditions."""
        s = self.transfer(bname, state)
        blk = self.cfg.blocks[bname]
        last = blk.instrs[-1] if blk.instrs else None
        if last and last.op in ("if_false", "if_true") and isinstance(last.arg1, str):
            return {(succ, edge): self.refine(s, last.arg1, edge == "true")
                    for succ, edge in blk.succs}
        return {(succ, edge): dict(s) for succ, edge in blk.succs}

    def run(self) -> "AnalysisResult[dict[str, Sign]]":
        names = list(self.cfg.blocks)
        IN: dict[str, dict[str, Sign]] = {n: dict(self.bottom) for n in names}
        OUT: dict[str, dict[tuple[str, str], dict[str, Sign]]] = {n: {} for n in names}
        visits: dict[str, int] = {n: 0 for n in names}
        work = list(names)
        queued = set(work)
        steps = 0
        while work:
            v = work.pop(0)
            queued.discard(v)
            acc: dict[str, Sign] | None = None
            for p in self.cfg.blocks[v].preds:
                for (succ, _), st in OUT.get(p, {}).items():
                    if succ == v:
                        acc = st if acc is None else self.join([acc, st])
            inp = acc if acc is not None else dict(self.bottom)
            if visits[v] >= 1:  # widen sign joins to ⊤ for termination
                inp = self.join([IN[v], inp])
            IN[v] = inp
            visits[v] += 1
            new_out = self.edge_out(v, inp)
            if new_out != OUT[v]:
                OUT[v] = new_out
                for succ, _ in self.cfg.blocks[v].succs:
                    if succ not in queued:
                        work.append(succ)
                        queued.add(succ)
            steps += 1
        flat_out = {n: self.transfer(n, IN[n]) for n in names}
        return AnalysisResult("Sign analysis (forward, may)", IN, flat_out, steps)


# ---------------------------------------------------------------------------
# Reaching definitions (forward, may)
# ---------------------------------------------------------------------------

def all_vars(cfg: CFG) -> set[str]:
    """Every *data* variable / temporary appearing in a CFG (labels excluded)."""
    out: set[str] = set()
    for ins in cfg.instrs:
        if ins.op == "label":
            continue
        for x in (ins.result, ins.arg1, ins.arg2):
            if isinstance(x, str):
                out.add(x)
        out.update(ins.args)
    return out


# Instructions that define ``result`` (used by reaching-defs / liveness)
DEF_OPS = {"const", "assign", "input", "new", "field_load", "array_load",
           "call", "param", "not", "neg", "+", "-", "*", "/", "%",
           "==", "!=", "<", "<=", ">", ">=", "&&", "||",
           "field_def", "array_def"}


def def_of(ins: Instr) -> tuple[str, int] | None:
    if ins.result and ins.op in DEF_OPS:
        return (ins.result, id(ins))
    return None


class ReachingDefinitions:
    """Forward may analysis: which assignments may reach each program point."""

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.idx: dict[int, Instr] = {id(ins): i for i, ins in enumerate(cfg.instrs)}
        self.all_defs: set[tuple[str, int]] = {
            d for ins in cfg.instrs if (d := def_of(ins)) is not None
        }

    def join(self, states: list[set[tuple[str, int]]]) -> set[tuple[str, int]]:
        out: set[tuple[str, int]] = set()
        for s in states:
            out |= s
        return out

    def transfer(self, bname: str, state: set[tuple[str, int]]) -> set[tuple[str, int]]:
        s = set(state)
        for ins in self.cfg.blocks[bname].instrs:
            d = def_of(ins)
            if d is not None:
                # Kill prior definitions of the same variable, then gen this one
                s = {x for x in s if x[0] != d[0]}
                s.add(d)
        return s

    def run(self) -> "AnalysisResult[set[tuple[str, int]]]":
        IN, OUT, iters = worklist(
            self.cfg, direction="forward", join=self.join,
            transfer=self.transfer, init={n: set() for n in self.cfg.blocks},
        )
        return AnalysisResult("Reaching definitions (forward, may)", IN, OUT, iters)

    def format_def(self, d: tuple[str, int]) -> str:
        return f"{d[0]}@{self.idx[d[1]]}"


# ---------------------------------------------------------------------------
# Expressions and gen/kill helpers
# ---------------------------------------------------------------------------

# Instructions that compute an expression (available / very-busy analyses)
EXPR_OPS = {"+", "-", "*", "/", "%", "neg", "not", "==", "!=",
            "<", "<=", ">", ">=", "&&", "||", "field_load", "array_load"}


def expr_of(ins: Instr) -> tuple | None:
    if ins.result and ins.op in EXPR_OPS:
        return (ins.op, ins.arg1, ins.arg2)
    return None


def uses(ins: Instr) -> set[str]:
    out: set[str] = set()
    for x in (ins.arg1, ins.arg2):
        if isinstance(x, str):
            out.add(x)
    if ins.op == "call":
        out.update(ins.args)
    return out


def def_var(ins: Instr) -> str | None:
    return ins.result if ins.result and ins.op in DEF_OPS else None


def expr_uses(e: tuple) -> set[str]:
    return {x for x in e[1:] if isinstance(x, str)}


def format_expr(e: tuple) -> str:
    op, a1, a2 = e
    if a2 is None:
        return f"{op}({a1})"
    return f"{a1} {op} {a2}"


class AvailableExpressions:
    """Forward must analysis: expressions certainly computed along all paths."""

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.universe = {e for ins in cfg.instrs if (e := expr_of(ins)) is not None}
        self.expr_defs: dict[str, set[tuple]] = {v: set() for v in all_vars(cfg)}
        for e in self.universe:
            for v in expr_uses(e):
                self.expr_defs.setdefault(v, set()).add(e)

    def join(self, states: list[set[tuple]]) -> set[tuple]:
        if not states:
            return set(self.universe)
        return set.intersection(*states)

    def transfer(self, bname: str, state: set[tuple]) -> set[tuple]:
        s = set(state)
        for ins in self.cfg.blocks[bname].instrs:
            d = def_var(ins)
            if d is not None:
                s -= self.expr_defs.get(d, set())
            e = expr_of(ins)
            if e is not None:
                s.add(e)
        return s

    def run(self) -> "AnalysisResult[set[tuple]]":
        IN = {n: (set() if n == self.cfg.entry else set(self.universe))
              for n in self.cfg.blocks}
        OUT = {n: set(self.universe) for n in self.cfg.blocks}
        IN, OUT, iters = worklist(
            self.cfg, direction="forward", join=self.join,
            transfer=self.transfer, init=IN,
        )
        # IN[entry] is always empty: no predecessor.
        OUT[self.cfg.entry] = self.transfer(self.cfg.entry, set())
        return AnalysisResult("Available expressions (forward, must)", IN, OUT, iters)


class LiveVariables:
    """Backward may analysis: variables whose current value may be used later."""

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.vars = all_vars(cfg)

    def join(self, states: list[set[str]]) -> set[str]:
        out: set[str] = set()
        for s in states:
            out |= s
        return out

    def transfer(self, bname: str, state: set[str]) -> set[str]:
        s = set(state)
        for ins in reversed(self.cfg.blocks[bname].instrs):
            d = def_var(ins)
            if d is not None:
                s.discard(d)
            s |= uses(ins)
        return s

    def run(self) -> "AnalysisResult[set[str]]":
        IN, OUT, iters = worklist(
            self.cfg, direction="backward", join=self.join,
            transfer=self.transfer, init={n: set() for n in self.cfg.blocks},
        )
        return AnalysisResult("Live variables (backward, may)", IN, OUT, iters)


class VeryBusyExpressions:
    """Backward must analysis: expressions certain to be evaluated on every path."""

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.universe = {e for ins in cfg.instrs if (e := expr_of(ins)) is not None}
        self.expr_defs: dict[str, set[tuple]] = {v: set() for v in all_vars(cfg)}
        for e in self.universe:
            for v in expr_uses(e):
                self.expr_defs.setdefault(v, set()).add(e)

    def join(self, states: list[set[tuple]]) -> set[tuple]:
                # Bottom of the must lattice: no expression holds on all paths
        if not states:
            return set()
        return set.intersection(*states)

    def transfer(self, bname: str, state: set[tuple]) -> set[tuple]:
        s = set(state)
        for ins in reversed(self.cfg.blocks[bname].instrs):
            e = expr_of(ins)
            if e is not None:
                s = {x for x in s if e not in expr_uses(x) or x == e}
                s.add(e)
            d = def_var(ins)
            if d is not None:
                s -= self.expr_defs.get(d, set())
        return s

    def run(self) -> "AnalysisResult[set[tuple]]":
        init = {n: set(self.universe) for n in self.cfg.blocks}
        init[self.cfg.exit] = set()
        IN, OUT, iters = worklist(
            self.cfg, direction="backward", join=self.join,
            transfer=self.transfer, init=init,
        )
        OUT[self.cfg.exit] = set()
        IN[self.cfg.exit] = self.transfer(self.cfg.exit, set())
        return AnalysisResult("Very busy expressions (backward, must)", IN, OUT, iters)


# ---------------------------------------------------------------------------
# Interval abstract domain with widening / narrowing (abstract interpretation)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Interval:
    lo: float = NEG_INF
    hi: float = POS_INF

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            object.__setattr__(self, "lo", POS_INF)
            object.__setattr__(self, "hi", NEG_INF)

    @property
    def is_bottom(self) -> bool:
        return self.lo > self.hi

    @property
    def is_top(self) -> bool:
        return self.lo == NEG_INF and self.hi == POS_INF

    @staticmethod
    def singleton(n: float) -> "Interval":
        return Interval(n, n)

    def contains(self, n: float) -> bool:
        return self.lo <= n <= self.hi

    def join(self, other: "Interval") -> "Interval":
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
        return Interval(min(self.lo, other.lo), max(self.hi, other.hi))

    def widen(self, other: "Interval") -> "Interval":
        """Out-of-bound endpoints jump to infinity to guarantee termination."""
        if self.is_bottom:
            return other
        if other.is_bottom:
            return self
                # Widening: divergent lower / upper bounds jump to -∞ / +∞
        lo = self.lo if other.lo >= self.lo else NEG_INF
        hi = self.hi if other.hi <= self.hi else POS_INF
        return Interval(lo, hi)

    def narrow(self, other: "Interval") -> "Interval":
        """Recover precision after widening (descending iteration)."""
        if other.is_bottom:
            return other
                # Narrowing: tighten bounds relaxed to ±∞ during widening
        lo = other.lo if self.lo == NEG_INF else max(self.lo, other.lo)
        hi = other.hi if self.hi == POS_INF else min(self.hi, other.hi)
        return Interval(lo, hi)

    def add(self, o: "Interval") -> "Interval":
        if self.is_bottom or o.is_bottom:
            return BOTTOM_I
        return Interval(sum_b(self.lo, o.lo), sum_b(self.hi, o.hi))

    def sub(self, o: "Interval") -> "Interval":
        if self.is_bottom or o.is_bottom:
            return BOTTOM_I
        return Interval(sum_b(self.lo, -o.hi), sum_b(self.hi, -o.lo))

    def neg(self) -> "Interval":
        if self.is_bottom:
            return BOTTOM_I
        return Interval(-self.hi, -self.lo)

    def mul(self, o: "Interval") -> "Interval":
        if self.is_bottom or o.is_bottom:
            return BOTTOM_I
        cands = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        # Guard against inf * 0 -> nan.
        cands = [c for c in cands if not math.isnan(c)]
        if not cands:
            return TOP_I
        return Interval(min(cands), max(cands))

    def div(self, o: "Interval") -> "Interval":
        if self.is_bottom or o.is_bottom or o.contains(0):
            return TOP_I
        return self.mul(Interval(1 / o.lo, 1 / o.hi) if o.lo != NEG_INF and o.hi != POS_INF
                        else TOP_I)

    def meet(self, o: "Interval") -> "Interval":
        return Interval(max(self.lo, o.lo), min(self.hi, o.hi))

    def __str__(self) -> str:
        if self.is_bottom:
            return "⊥"
        lo = "-∞" if self.lo == NEG_INF else str(fmt_num(self.lo))
        hi = "+∞" if self.hi == POS_INF else str(fmt_num(self.hi))
        return f"[{lo}, {hi}]"


def fmt_num(x: float) -> object:
    return int(x) if isinstance(x, float) and math.isfinite(x) and x.is_integer() else x


def sum_b(a: float, b: float) -> float:
    if a == NEG_INF and b == POS_INF or a == POS_INF and b == NEG_INF:
        return NEG_INF  # unreachable in well-formed intervals, keep total
    return a + b


BOTTOM_I = Interval(POS_INF, NEG_INF)
TOP_I = Interval()


class IntervalState:
    """Map from variable to Interval; ``None`` represents ⊥ (unreachable)."""

    def __init__(self, vars_: Iterable[str], top: bool = False):
        self.values: dict[str, Interval] = {
            v: (TOP_I if top else BOTTOM_I) for v in vars_
        }

    def copy(self) -> "IntervalState":
        s = IntervalState([])
        s.values = dict(self.values)
        return s

    @property
    def is_bottom(self) -> bool:
        return any(v.is_bottom for v in self.values.values())

    def join(self, other: "IntervalState") -> "IntervalState":
        s = IntervalState([])
        s.values = {v: self.values[v].join(other.values[v]) for v in self.values}
        return s

    def widen(self, other: "IntervalState") -> "IntervalState":
        s = IntervalState([])
        s.values = {v: self.values[v].widen(other.values[v]) for v in self.values}
        return s

    def narrow(self, other: "IntervalState") -> "IntervalState":
        s = IntervalState([])
        s.values = {v: self.values[v].narrow(other.values[v]) for v in self.values}
        return s

    def __eq__(self, other: object) -> bool:
        return isinstance(other, IntervalState) and self.values == other.values

    def __str__(self) -> str:
        items = [f"{k}{v}" for k, v in self.values.items()
                 if not k.startswith("%") and not v.is_top and not v.is_bottom]
        return ", ".join(items) if items else "⊤"


class IntervalAnalysis:
    """Abstract interpretation with interval domain, edge refinement,
    widening (for termination on loops) and narrowing (for precision)."""

        # Delay widening for a few iterations to preserve initial precision
    WIDEN_DELAY = 2
        # Cap descending iterations so narrowing always terminates
    NARROW_ROUNDS = 6

    def __init__(self, cfg: CFG):
        self.cfg = cfg
        self.vars = sorted(all_vars(cfg))
        self.bottom = IntervalState(self.vars)
        self.defs: dict[str, Instr] = {}
        for ins in cfg.instrs:
            if ins.op in EXPR_OPS and ins.result:
                self.defs[ins.result] = ins

    def eval_instr(self, ins: Instr, st: IntervalState) -> None:
        v = st.values
        def get(x: object) -> Interval:
            if isinstance(x, str):
                return v.get(x, TOP_I)
            if isinstance(x, int):
                return Interval.singleton(x)
            return TOP_I
        op, dst = ins.op, ins.result
        if dst is None or dst not in v:
            return
        if op == "const":
            v[dst] = Interval.singleton(int(ins.arg1))
        elif op == "assign":
            v[dst] = get(ins.arg1)
        elif op in ("param", "input", "new", "field_load", "array_load", "call"):
            v[dst] = TOP_I
        elif op == "+":
            v[dst] = get(ins.arg1).add(get(ins.arg2))
        elif op == "-":
            v[dst] = get(ins.arg1).sub(get(ins.arg2))
        elif op == "*":
            v[dst] = get(ins.arg1).mul(get(ins.arg2))
        elif op == "/":
            v[dst] = get(ins.arg1).div(get(ins.arg2))
        elif op == "%":
            v[dst] = TOP_I
        elif op == "neg":
            v[dst] = get(ins.arg1).neg()
        elif op == "not":
            a = get(ins.arg1)
            v[dst] = (Interval.singleton(1) if a.hi <= 0 and not a.is_bottom
                      else Interval.singleton(0) if a.lo >= 1 and not a.is_bottom
                      else Interval(0, 1) if not a.is_bottom else BOTTOM_I)
        elif op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
            a, b = get(ins.arg1), get(ins.arg2)
            if a.is_bottom or b.is_bottom:
                v[dst] = BOTTOM_I
            elif op == ">" and (a.lo > b.hi):
                v[dst] = Interval.singleton(1)
            elif op == ">" and (a.hi <= b.lo):
                v[dst] = Interval.singleton(0)
            elif op == ">=" and (a.lo >= b.hi):
                v[dst] = Interval.singleton(1)
            elif op == ">=" and (a.hi < b.lo):
                v[dst] = Interval.singleton(0)
            elif op == "<" and (a.hi < b.lo):
                v[dst] = Interval.singleton(1)
            elif op == "<" and (a.lo >= b.hi):
                v[dst] = Interval.singleton(0)
            elif op == "<=" and (a.hi <= b.lo):
                v[dst] = Interval.singleton(1)
            elif op == "<=" and (a.lo > b.hi):
                v[dst] = Interval.singleton(0)
            elif op == "==" and not a.is_bottom and not b.is_bottom:
                if a.lo == a.hi and b.lo == b.hi:
                    v[dst] = Interval.singleton(int(a.lo == b.lo))
                elif a.hi < b.lo or a.lo > b.hi:
                    v[dst] = Interval.singleton(0)
                else:
                    v[dst] = Interval(0, 1)
            elif op == "!=" and not a.is_bottom and not b.is_bottom:
                if a.lo == a.hi and b.lo == b.hi:
                    v[dst] = Interval.singleton(int(a.lo != b.lo))
                elif a.hi < b.lo or a.lo > b.hi:
                    v[dst] = Interval.singleton(1)
                else:
                    v[dst] = Interval(0, 1)
            else:
                v[dst] = Interval(0, 1)

    def transfer_block(self, bname: str, inp: IntervalState) -> dict[str, IntervalState]:
        """Return OUT state per outgoing edge (with branch condition refinement)."""
        st = inp.copy()
        blk = self.cfg.blocks[bname]
        for ins in blk.instrs:
            self.eval_instr(ins, st)
        outs: dict[str, IntervalState] = {}
        last = blk.instrs[-1] if blk.instrs else None
        if last and last.op in ("if_false", "if_true") and isinstance(last.arg1, str):
            taken = last.op == "if_true"
            for succ, edge in blk.succs:
                truth = (edge == "true")
                s = st.copy()
                self.refine(s, last.arg1, truth)
                outs[(succ, edge)] = s
        else:
            for succ, edge in blk.succs:
                outs[(succ, edge)] = st.copy()
        return outs

        # Propagate comparison bounds backwards into operand intervals (relational refinement)
    def refine(self, st: IntervalState, cond_var: str, truth: bool, depth: int = 0) -> None:
        """Backward condition refinement along a branch edge (relational pruning)."""
        if depth > 4 or cond_var not in st.values:
            return
        v = st.values
        v[cond_var] = v[cond_var].meet(Interval.singleton(1 if truth else 0))
        if v[cond_var].is_bottom:
            return
        ins = self.defs.get(cond_var)
        if ins is None:
            return
        op, a1, a2 = ins.op, ins.arg1, ins.arg2
        def set_bound(name: object, iv: Interval) -> None:
            if isinstance(name, str) and name in v:
                v[name] = v[name].meet(iv)
        def get(name: object) -> Interval:
            return v.get(name, TOP_I) if isinstance(name, str) else (
                Interval.singleton(name) if isinstance(name, int) else TOP_I)
        if op == "not":
            self.refine(st, a1, not truth, depth + 1)
            return
        if op in ("&&", "and"):
            if truth:
                self.refine(st, a1, True, depth + 1)
                self.refine(st, a2, True, depth + 1)
            return
        if op in ("||", "or"):
            if not truth:
                self.refine(st, a1, False, depth + 1)
                self.refine(st, a2, False, depth + 1)
            return
        # Effective comparison when the condition variable is constrained.
        eff = op
        lhs, rhs = a1, a2
        if v[cond_var].lo == 1 and v[cond_var].hi == 1 and op in ("==", "!=", "<", "<=", ">", ">="):
            pass
        elif v[cond_var].lo == 0 and v[cond_var].hi == 0:
            eff = {"==": "!=", "!=": "==", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}.get(op, op)
        else:
            return
        if eff in ("==", "!=", "<", "<=", ">", ">="):
            la, ra = get(lhs), get(rhs)
            if la.is_bottom or ra.is_bottom:
                return
            # Normalize to lhs <rel> rhs by swapping if needed.
            if eff in ("==", "!="):
                set_bound(lhs, ra)
                set_bound(rhs, la)
            elif eff in (">", ">="):
                delta = 1 if eff == ">" else 0
                set_bound(lhs, Interval(ra.lo + delta, POS_INF))
                set_bound(rhs, Interval(NEG_INF, la.hi - delta))
            elif eff in ("<", "<="):
                delta = -1 if eff == "<" else 0
                set_bound(lhs, Interval(NEG_INF, ra.hi + delta))
                set_bound(rhs, Interval(la.lo - delta, POS_INF))

    def _pred_out(self, OUT: dict[str, dict[tuple[str, str], IntervalState]],
                  v: str) -> IntervalState:
        """Join the edge-refined OUT states of all predecessors of v."""
        acc: IntervalState | None = None
        for p in self.cfg.blocks[v].preds:
            for (succ, edge), st in OUT.get(p, {}).items():
                if succ == v:
                    acc = st if acc is None else acc.join(st)
        return acc if acc is not None else self.bottom.copy()

    def run(self) -> "IntervalResult":
        """Ascending iteration with delayed widening, then descending narrowing."""
        names = list(self.cfg.blocks)
        IN: dict[str, IntervalState] = {n: self.bottom.copy() for n in names}
        OUT: dict[str, dict[tuple[str, str], IntervalState]] = {n: {} for n in names}
        visits: dict[str, int] = {n: 0 for n in names}
        work = list(names)
        in_queue = set(work)
        widenings = 0
        iterations = 0
        while work:
            v = work.pop(0)
            in_queue.discard(v)
            joined = self._pred_out(OUT, v)
            if v == self.cfg.entry:
                joined = self.bottom.copy()  # entry has no predecessors
            # Enable widening once a block is revisited (typically a loop header)
            if visits[v] >= self.WIDEN_DELAY:
                widened = IN[v].widen(joined)
                if widened != IN[v]:
                    widenings += 1
                IN[v] = widened
            else:
                IN[v] = joined
            visits[v] += 1
            new_out = self.transfer_block(v, IN[v])
            if new_out != OUT[v]:
                OUT[v] = new_out
                for succ, _ in self.cfg.blocks[v].succs:
                    if succ not in in_queue:
                        work.append(succ)
                        in_queue.add(succ)
            iterations += 1

        # Narrowing: descending iteration starting from the post-widening fixpoint.
        for _ in range(self.NARROW_ROUNDS):
            changed = False
            for v in names:
                cand = self._pred_out(OUT, v)
                if v == self.cfg.entry:
                    cand = self.bottom.copy()
                narrowed = IN[v].narrow(cand)
                if narrowed != IN[v]:
                    IN[v] = narrowed
                    OUT[v] = self.transfer_block(v, IN[v])
                    changed = True
            if not changed:
                break
        return IntervalResult(IN, OUT, iterations, widenings)


# ---------------------------------------------------------------------------
# Result containers and reporting
# ---------------------------------------------------------------------------

@dataclass
class AnalysisResult(Generic[T]):
    name: str
    IN: dict[str, T]
    OUT: dict[str, T]
    iterations: int

    def table(self, cfg: CFG, formatter: Callable[[T], str] = str) -> str:
        lines = [f"=== {self.name} (fixed point in {self.iterations} worklist steps) ==="]
        for b in cfg.blocks:
            lines.append(f"  {b:>4} IN : {formatter(self.IN[b])}")
            lines.append(f"       OUT: {formatter(self.OUT[b])}")
        return "\n".join(lines)


@dataclass
class IntervalResult:
    IN: dict[str, IntervalState]
    OUT: dict[str, dict[tuple[str, str], IntervalState]]
    iterations: int
    widenings: int

    def at(self, cfg: CFG, instr: Instr) -> dict[str, Interval]:
        """Interval state immediately *before* ``instr`` (within its block)."""
        bname = next((b for b, blk in cfg.blocks.items() if instr in blk.instrs), None)
        if bname is None:
            return {v: TOP_I for v in self.IN[cfg.exit].values} if cfg.exit in self.IN else {}
        st = self.IN[bname].copy()
        ia = IntervalAnalysis(cfg)
        for ins in cfg.blocks[bname].instrs:
            if ins is instr:
                break
            ia.eval_instr(ins, st)
        return st.values

    def assert_checks(self, cfg: CFG) -> list[dict]:
        """Return one report per assert: proven safe / possibly failing / unreachable."""
        checks = []
        for ins in cfg.instrs:
            if ins.op != "assert":
                continue
            env = self.at(cfg, ins)
            cond = env.get(ins.arg1, TOP_I) if isinstance(ins.arg1, str) else TOP_I
            if cond.is_bottom:
                verdict = "unreachable"
                        # Condition interval ⊆ [1, +∞] ⇒ assertion is provably true
            elif cond.lo >= 1:
                verdict = "proven"
            elif cond.hi <= 0:
                verdict = "definitely fails"
            else:
                verdict = "unknown (may fail)"
            checks.append({
                "line": ins.line, "label": ins.meta, "verdict": verdict,
                "condition_interval": str(cond),
                "state": {k: str(v) for k, v in env.items()
                          if not k.startswith("%") and not v.is_top and not v.is_bottom}
            })
        return checks

    def table(self, cfg: CFG) -> str:
        lines = [f"=== Interval analysis ({self.iterations} steps, {self.widenings} widenings) ==="]
        for b, blk in cfg.blocks.items():
            lines.append(f"  {b:>4} IN : {self.IN[b]}")
            for (succ, edge), st in self.OUT[b].items():
                lines.append(f"       OUT[{edge} -> {succ}]: {st}")
        for c in self.assert_checks(cfg):
            lines.append(f"  assert({c['label']}) @ line {c['line']}: "
                         f"{c['verdict']} (cond ∈ {c['condition_interval']})")
        return "\n".join(lines)
