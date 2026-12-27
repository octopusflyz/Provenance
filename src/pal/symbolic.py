"""Z3-backed symbolic execution, concolic testing, and counterexample search.

State is ``(symbolic store, call stack, path condition, coverage trace)``.
Branches fork the state and conjoin the branch condition; assertions are
checked via ``Cond ∧ ¬assert_cond`` satisfiability and produce concrete
counterexamples from the Z3 model. Abstract object locations resolved by
``pal.pointer`` guide symbolic field/array loads, coupling static pointer
analysis with dynamic symbolic execution.

The concolic engine implements the EGT/Concolic idea: run a concrete input,
record the symbolic path constraints, negate one branch at a time, solve for
new inputs, and repeat (with concrete fallback when SMT solving fails).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import random
from typing import Any, Optional

import z3

from .ir import CFG, Instr, ProgramIR
from .pointer import InterproceduralPointerAnalysis, PointerResult


# ---------------------------------------------------------------------------
# TAC program view with label-indexed frames
# ---------------------------------------------------------------------------

@dataclass
class FuncView:
    name: str
    instrs: list[Instr]
    labels: dict[str, int]
    params: list[str]

    def __init__(self, name: str, instrs: list[Instr], params: list[str]):
        self.name = name
        self.instrs = instrs
        self.labels = {ins.label: i for i, ins in enumerate(instrs) if ins.label}
        self.params = params


class TACProgram:
    def __init__(self, pir: ProgramIR):
        self.views: dict[str, FuncView] = {}
        for name, instrs in pir.tac.items():
            self.views[name] = FuncView(name, instrs, pir.prog.get(name).params)
        self.pir = pir

    def view(self, name: str) -> FuncView:
        return self.views[name]


# ---------------------------------------------------------------------------
# Symbolic / concolic results
# ---------------------------------------------------------------------------

@dataclass
class Bug:
    line: int
    label: str
    function: str
    counterexample: dict[str, int]
    path: list[str]
    kind: str = "assertion failure"

    def __str__(self) -> str:
        ce = ", ".join(f"{k}={v}" for k, v in sorted(self.counterexample.items())) or "∅"
        return f"[{self.kind}] {self.function} line {self.line} ({self.label}): " \
               f"counterexample {{{ce}}} | path: {' -> '.join(self.path)}"


@dataclass
class SymFrame:
    fn: str
    pc: int = 0
    env: dict[str, Any] = field(default_factory=dict)
    ret_var: Optional[str] = None


@dataclass
class SymState:
    frames: list[SymFrame]
    store: dict[tuple[int, str], Any] = field(default_factory=dict)
    next_obj: int = 1
    path_cond: list[Any] = field(default_factory=list)
    branches: list[tuple[str, Any, bool]] = field(default_factory=list)
    trace: list[tuple[str, int]] = field(default_factory=list)
    inputs: dict[str, Any] = field(default_factory=dict)  # symbolic name -> z3 expr
    steps: int = 0


@dataclass
class SymbolicResult:
    bugs: list[Bug] = field(default_factory=list)
    states_explored: int = 0
    complete: bool = True
    covered: set[tuple[str, int]] = field(default_factory=set)
    smt_queries: int = 0

    def table(self) -> str:
        lines = [f"=== Symbolic execution: {self.states_explored} states, "
                 f"{self.smt_queries} SMT queries, "
                 f"{len(self.covered)} TAC instructions covered "
                 f"({'complete' if self.complete else 'INCOMPLETE / bound reached'}) ==="]
        if not self.bugs:
            lines.append("  No assertion violations found.")
        for b in self.bugs[:20]:
            lines.append("  " + str(b))
        return "\n".join(lines)


def z3_bool(e: Any) -> Any:
    return e != 0 if z3.is_int(e) or isinstance(e, int) else e


def sat(solver: z3.Solver, extra: Any, queries: list[int]) -> Optional[z3.ModelRef]:
    queries[0] += 1
    solver.push()
    solver.add(extra)
    res = solver.check()
    if res == z3.sat:
        model = solver.model()
        solver.pop()
        return model
    solver.pop()
    return None


def extract_model(model: z3.ModelRef, inputs: dict[str, Any],
                  symbolic_to_name: dict[str, str]) -> dict[str, int]:
    out: dict[str, int] = {}
    for sym, zvar in inputs.items():
        name = symbolic_to_name.get(sym, sym)
        val = model.eval(zvar, model_completion=True)
        try:
            out[name] = val.as_long()
        except (AttributeError, ValueError):
            out[name] = 0
    return out


# ---------------------------------------------------------------------------
# Symbolic executor
# ---------------------------------------------------------------------------

class SymbolicExecutor:
    """Path-exploring symbolic executor over PAL TAC with Z3."""

    def __init__(self, pir: ProgramIR, pointer: Optional[PointerResult] = None,
                 max_paths: int = 200, max_steps: int = 600,
                 timeout_ms: int = 15000):
        self.prog = TACProgram(pir)
        self.pir = pir
        self.pointer = pointer
        self.max_paths = max_paths
        self.max_steps = max_steps
        self.timeout_ms = timeout_ms

    def _eval(self, x: Any, env: dict[str, Any]) -> Any:
        if isinstance(x, int):
            return z3.IntVal(x)
        if isinstance(x, str):
            return env.get(x, z3.IntVal(0))
        return x

    def _apply_op(self, ins: Instr, env: dict[str, Any],
                  st: SymState) -> Optional[Any]:
        """Return the symbolic result of a pure instruction, or None."""
        a = self._eval(ins.arg1, env)
        b = self._eval(ins.arg2, env)
        op = ins.op
        if op == "const":
            return z3.IntVal(int(ins.arg1))
        if op == "assign":
            return a
        if op == "input":
                        # Disambiguate repeated ``input`` calls with a per-name ordinal
            sym = f"{ins.meta}#{len(st.inputs)}"
            zvar = z3.Int(sym)
            st.inputs[sym] = zvar
            return zvar
        if op == "new":
            oid = st.next_obj
            st.next_obj += 1
            env[ins.result] = z3.IntVal(oid)  # object handle is concrete
            return z3.IntVal(oid)
        if op in ("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!="):
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            if op == "*":
                return a * b
            if op == "/":
                return a / b
            if op == "%":
                return a % b
            return {"<": lambda: a < b, "<=": lambda: a <= b,
                    ">": lambda: a > b, ">=": lambda: a >= b,
                    "==": lambda: a == b, "!=": lambda: a != b}[op]()
        if op == "neg":
            return -a
        if op == "not":
            return z3.If(z3_bool(a), z3.IntVal(0), z3.IntVal(1))
        if op in ("&&", "||"):
            return z3.If(z3.And(z3_bool(a), z3_bool(b)) if op == "&&"
                         else z3.Or(z3_bool(a), z3_bool(b)),
                         z3.IntVal(1), z3.IntVal(0))
        if op in ("field_load", "array_load"):
            return self._load(ins, env, st)
        return None

    def _candidate_objects(self, base_var: str, base_val: Any,
                           st: SymState, frame: SymFrame) -> list[int]:
        """Resolve possible abstract object ids via pointer analysis / concrete value."""
        if z3.is_int_value(base_val):
            return [base_val.as_long()]
        key = f"{frame.fn}:{base_var}"
        pts = self.pointer.of(key) if self.pointer else set()
        # Also try unqualified name (for main/local variables).
        if not pts and self.pointer:
            pts = self.pointer.of(base_var)
        ids = set()
        for obj in pts:
            # obj(...) names are deterministic from allocation temp names.
            ids.add(abs(hash(obj)) % 100000 + 1)
        return sorted(ids) or [1]

    def _load(self, ins: Instr, env: dict[str, Any], st: SymState) -> Any:
        base_var = ins.arg1 if isinstance(ins.arg1, str) else ""
        base_val = self._eval(ins.arg1, env)
        fld = ins.arg2 if ins.op == "field_load" else "*"
        oids = self._candidate_objects(base_var, base_val, st, st.frames[-1])
                # Over-approximate multi-target loads with the sum of candidate cells
        if len(oids) == 1:
            return st.store.get((oids[0], fld), z3.IntVal(0))
        return z3.Sum([st.store.get((o, fld), z3.IntVal(0)) for o in oids])

    def run(self) -> SymbolicResult:
        res = SymbolicResult()
        solver = z3.Solver()
        solver.set("timeout", self.timeout_ms)
        queries = [0]
        name_of: dict[str, str] = {}
        init = SymState([SymFrame("main")])
        work = [init]
        visited_trace: set[tuple[tuple[str, int], ...]] = set()

        while work and res.states_explored < self.max_paths:
            st = work.pop(0)
            res.states_explored += 1
            solver.reset()
            solver.add(*st.path_cond)
            dead = False

            while st.frames:
                frame = st.frames[-1]
                view = self.prog.view(frame.fn)
                st.steps += 1
                if st.steps > self.max_steps:
                    res.complete = False
                    break
                if frame.pc >= len(view.instrs):
                    if len(st.frames) == 1:
                        res.covered.add((frame.fn, -1))
                    else:
                        st.frames.pop()
                        continue
                    break
                ins = view.instrs[frame.pc]
                frame.pc += 1
                st.trace.append((frame.fn, frame.pc - 1))
                res.covered.add((frame.fn, frame.pc - 1))
                op = ins.op

                if op in ("label", "param", "print", "field_def", "array_def"):
                    continue

                if op == "goto":
                    frame.pc = view.labels[ins.arg2]
                    continue

                if op in ("if_false", "if_true"):
                    cond = z3_bool(self._eval(ins.arg1, frame.env))
                    truth = (op == "if_true")
                    target = view.labels[ins.arg2]
                    fallthrough = frame.pc
                    for branch_truth, dest in ((truth, target), (not truth, fallthrough)):
                        bcond = cond if branch_truth else z3.Not(cond)
                                                # Prune infeasible branches using Z3 satisfiability
                        m = sat(solver, bcond, queries)
                        if m is None:
                            continue
                        child = SymState(
                            frames=[SymFrame(f.fn, f.pc, dict(f.env), f.ret_var)
                                    for f in st.frames],
                            store=dict(st.store), next_obj=st.next_obj,
                            path_cond=st.path_cond + [bcond],
                            branches=st.branches + [(f"{frame.fn}:{ins.line}", bcond, branch_truth)],
                            trace=list(st.trace), inputs=dict(st.inputs),
                            steps=st.steps)
                        child.frames[-1].pc = dest
                        sig = tuple(child.trace)
                        if sig in visited_trace:
                            continue
                        visited_trace.add(sig)
                        work.append(child)
                    dead = True
                    break

                if op == "assert":
                    cond = z3_bool(self._eval(ins.arg1, frame.env))
                                        # Counterexample exists iff Cond ∧ ¬assert is satisfiable
                    m = sat(solver, z3.Not(cond), queries)
                    if m is not None:
                        ce = extract_model(m, st.inputs, name_of)
                        res.bugs.append(Bug(
                            ins.line, ins.meta, frame.fn, ce,
                            [b[0] for b in st.branches]))
                    solver.add(cond)
                    st.path_cond.append(cond)
                    continue

                if op == "call" and ins.target in self.prog.views:
                    callee = self.prog.view(ins.target)
                    args = [self._eval(a, frame.env) for a in ins.args]
                    cenv = {p: v for p, v in zip(callee.params, args)}
                    # Push a callee frame; ``ret`` writes back to the call result
                    st.frames.append(SymFrame(ins.target, 0, cenv, ins.result))
                    continue

                if op == "ret":
                    val = self._eval(ins.arg1, frame.env) if ins.arg1 is not None else None
                    st.frames.pop()
                    if st.frames and frame.ret_var:
                        st.frames[-1].env[frame.ret_var] = val if val is not None else z3.IntVal(0)
                    if not st.frames:
                        break
                    continue

                if op in ("field_store", "array_store"):
                    base_var = ins.meta
                    base_val = self._eval(base_var, frame.env)
                    val = self._eval(ins.arg1, frame.env)
                    fld = ins.arg2 if op == "field_store" else "*"
                    for oid in self._candidate_objects(base_var, base_val, st, frame):
                        st.store[(oid, fld)] = val
                    continue

                val = self._apply_op(ins, frame.env, st)
                if val is not None and ins.result:
                    frame.env[ins.result] = val
                if sat is not None:
                    if solver.check() == z3.unsat:
                        dead = True
                        break

            res.smt_queries += queries[0]
            queries[0] = 0
        if work:
            res.complete = False
        return res


# ---------------------------------------------------------------------------
# Concolic / EGT testing engine
# ---------------------------------------------------------------------------

@dataclass
class ConcreteStep:
    fn: str
    pc: int
    ins: Instr


class ConcolicTester:
    """Concrete execution + symbolic path constraints + branch-flip solving.

    When Z3 returns ``unknown`` (nonlinear arithmetic, timeout) the engine
    falls back to concrete input mutation so testing still makes progress
    (the concrete remediation step of concolic / EGT execution).
    """

    def __init__(self, pir: ProgramIR, max_iterations: int = 30,
                 max_steps: int = 1000, timeout_ms: int = 5000, seed: int = 0):
        self.prog = TACProgram(pir)
        self.max_iterations = max_iterations
        self.max_steps = max_steps
        self.timeout_ms = timeout_ms
        self.seed = seed

    def concrete_run(self, inputs: dict[str, int]) -> tuple[list[Bug],
                                                            list[tuple[str, Any, bool]],
                                                            set[tuple[str, int]]]:
        """Run one concrete input, returning bugs, symbolic path constraints, coverage."""
        frames = [SymFrame("main")]
        store: dict[tuple[int, str], int] = {}
        next_obj = 1
        path: list[tuple[str, Any, bool]] = []
        bugs: list[Bug] = []
        covered: set[tuple[str, int]] = set()
        input_idx: dict[str, int] = {}
        steps = 0
        sym_trace: dict[str, Any] = {}

        def sym(x: Any) -> Any:
            if isinstance(x, int):
                return z3.IntVal(x)
            if isinstance(x, str):
                return sym_trace.get(x, z3.IntVal(0))
            return x

        while frames and steps < self.max_steps:
            steps += 1
            frame = frames[-1]
            view = self.prog.view(frame.fn)
            if frame.pc >= len(view.instrs):
                frames.pop()
                continue
            ins = view.instrs[frame.pc]
            frame.pc += 1
            covered.add((frame.fn, frame.pc - 1))
            op = ins.op
            env = frame.env

            def val(x: Any) -> int:
                if isinstance(x, int):
                    return x
                if isinstance(x, str):
                    return env.get(x, 0)
                return 0

            if op == "label" or op == "param" or op in ("print", "field_def", "array_def"):
                continue
            if op == "goto":
                frame.pc = view.labels[ins.arg2]
                continue
            if op == "const":
                v = int(ins.arg1)
                env[ins.result] = v
                sym_trace[ins.result] = z3.IntVal(v)
            elif op == "assign":
                env[ins.result] = val(ins.arg1)
                sym_trace[ins.result] = sym(ins.arg1)
            elif op == "input":
                k = input_idx.get(ins.meta, 0)
                input_idx[ins.meta] = k + 1
                key = f"{ins.meta}#{k}"
                v = inputs.get(key, inputs.get(ins.meta, self.seed + k + 1))
                env[ins.result] = v
                zvar = z3.Int(key)
                sym_trace[ins.result] = zvar
            elif op == "new":
                env[ins.result] = next_obj
                sym_trace[ins.result] = z3.IntVal(next_obj)
                next_obj += 1
            elif op in ("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!="):
                a, b = val(ins.arg1), val(ins.arg2)
                if op == "+":
                    v = a + b
                elif op == "-":
                    v = a - b
                elif op == "*":
                    v = a * b
                elif op == "/":
                    v = int(a / b) if b != 0 else 0
                elif op == "%":
                    v = a % b if b != 0 else 0
                else:
                    v = int({"<": a < b, "<=": a <= b, ">": a > b,
                             ">=": a >= b, "==": a == b, "!=": a != b}[op])
                env[ins.result] = v
                sa, sb = sym(ins.arg1), sym(ins.arg2)
                sym_trace[ins.result] = {
                    "+": lambda: sa + sb, "-": lambda: sa - sb, "*": lambda: sa * sb,
                    "/": lambda: sa / sb, "%": lambda: sa % sb,
                    "<": lambda: z3.If(sa < sb, 1, 0), "<=": lambda: z3.If(sa <= sb, 1, 0),
                    ">": lambda: z3.If(sa > sb, 1, 0), ">=": lambda: z3.If(sa >= sb, 1, 0),
                    "==": lambda: z3.If(sa == sb, 1, 0), "!=": lambda: z3.If(sa != sb, 1, 0),
                }[op]()
            elif op == "neg":
                env[ins.result] = -val(ins.arg1)
                sym_trace[ins.result] = -sym(ins.arg1)
            elif op == "not":
                env[ins.result] = int(not val(ins.arg1))
                sym_trace[ins.result] = z3.If(sym(ins.arg1) != 0, 0, 1)
            elif op in ("&&", "||"):
                a, b = val(ins.arg1), val(ins.arg2)
                env[ins.result] = int(bool(a) and bool(b)) if op == "&&" else int(bool(a) or bool(b))
                sa, sb = sym(ins.arg1) != 0, sym(ins.arg2) != 0
                sym_trace[ins.result] = z3.If(z3.And(sa, sb) if op == "&&" else z3.Or(sa, sb), 1, 0)
            elif op in ("if_false", "if_true"):
                    cond = val(ins.arg1)
                    truth = (op == "if_true") if cond != 0 else (op == "if_false")
                    c = sym(ins.arg1) != 0
                    # Record the branch's own guard (without prefix paths) so
                    # concolic branch flipping can solve each branch directly.
                    path.append((f"{frame.fn}:{ins.line}",
                                 c if (truth == (op == "if_true")) else z3.Not(c), truth))
                    if truth:
                        frame.pc = view.labels[ins.arg2]
            elif op == "assert":
                cond = val(ins.arg1)
                if cond == 0:
                    bugs.append(Bug(ins.line, ins.meta, frame.fn,
                                    dict(inputs), [p[0] for p in path],
                                    "concrete assertion failure"))
                    # Continue exploring after concrete failure.
            elif op == "call" and ins.target in self.prog.views:
                callee = self.prog.view(ins.target)
                args = [val(a) for a in ins.args]
                frames.append(SymFrame(ins.target, 0,
                                       {p: v for p, v in zip(callee.params, args)},
                                       ins.result))
                for p, a in zip(callee.params, ins.args):
                    sym_trace[p] = sym(a)
            elif op == "ret":
                rv = val(ins.arg1) if ins.arg1 is not None else 0
                rvs = sym(ins.arg1) if ins.arg1 is not None else z3.IntVal(0)
                frames.pop()
                if frames and frame.ret_var:
                    frames[-1].env[frame.ret_var] = rv
                    sym_trace[frame.ret_var] = rvs
                if not frames:
                    break
            elif op in ("field_store", "array_store"):
                base = val(ins.meta)
                fld = ins.arg2 if op == "field_store" else "*"
                store[(base, fld)] = val(ins.arg1)
                sym_trace[(base, fld)] = sym(ins.arg1)
            elif op in ("field_load", "array_load"):
                base = val(ins.arg1)
                fld = ins.arg2 if op == "field_load" else "*"
                env[ins.result] = store.get((base, fld), 0)
                sym_trace[ins.result] = sym_trace.get((base, fld), z3.IntVal(0))
        return bugs, path, covered

    def run(self, seeds: Optional[list[dict[str, int]]] = None) -> "ConcolicResult":
        result = ConcolicResult()
        seeds = seeds or [{"@seed": self.seed}]
        queue: list[dict[str, int]] = list(seeds)
        seen_inputs: set[tuple[tuple[str, int], ...]] = set()
        rng = random.Random(self.seed)
        it = 0

        while queue and it < self.max_iterations:
            raw = queue.pop(0)
            sig = tuple(sorted((k, v) for k, v in raw.items() if k != "@seed"))
            if sig in seen_inputs:
                continue
            seen_inputs.add(sig)
            it += 1
            inputs = {s: v for s, v in raw.items() if s != "@seed"}
            bugs, path, covered = self.concrete_run(inputs)
            result.covered |= covered
            result.iterations += 1
            for b in bugs:
                if not any(x.line == b.line and x.counterexample == b.counterexample
                           for x in result.bugs):
                    result.bugs.append(b)

            # Branch-flip: negate each prefix branch and solve for new inputs.
            for i in range(len(path)):
                s = z3.Solver()
                s.set("timeout", self.timeout_ms)
                s.add(*(c for _, c, _ in path[:i]))
                s.add(z3.Not(path[i][1]))
                                # Concolic branch flip: negate one path constraint and solve
                if s.check() == z3.sat:
                    m = s.model()
                    new_in: dict[str, int] = {}
                    for var in m.decls():
                        try:
                            new_in[str(var)] = m[var].as_long()
                        except (AttributeError, ValueError):
                            pass
                    queue.append(new_in)
                else:
                    # Concrete input mutation fallback when SMT solving fails (EGT)
                    mut = dict(inputs)
                    for k in list(mut):
                        if rng.random() < 0.5:
                            mut[k] += rng.choice([-2, -1, 1, 2, 5])
                    if not mut:
                        mut = {f"arg#{j}": rng.randint(-10, 10) for j in range(2)}
                    queue.append(mut)
        return result


@dataclass
class ConcolicResult:
    bugs: list[Bug] = field(default_factory=list)
    covered: set[tuple[str, int]] = field(default_factory=set)
    iterations: int = 0

    def table(self) -> str:
        lines = [f"=== Concolic / EGT testing: {self.iterations} runs, "
                 f"{len(self.covered)} TAC instructions covered ==="]
        if not self.bugs:
            lines.append("  No assertion violations found.")
        for b in self.bugs[:20]:
            lines.append("  " + str(b))
        return "\n".join(lines)
