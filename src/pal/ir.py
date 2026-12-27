"""Three-address code (TAC) and control-flow graph (CFG).

Every TAC instruction carries exactly one operator. Basic blocks are formed by
the classic leader rules: first statement, jump targets, and the statement
immediately following a jump/branch. CFG edges are annotated ``true`` /
``false`` for conditional branches and ``uncond`` otherwise.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional

from .syntax import (
    Alloc, ArrayLoad, Assert, Assign, Binary, BoolLit, Break, Call, Expr,
    ExprStmt, FieldLoad, Function, If, Input, IntLit, Print, Program, Return,
    Stmt, Unary, VarRef, While, flatten,
)


@dataclass
class Instr:
    """A three-address instruction: ``result = op(arg1, arg2)``."""
    op: str
    result: Optional[str]
    arg1: Optional[object] = None
    arg2: Optional[object] = None
    line: int = 0
    label: str = ""
    # For 'call': target function and argument variable names.
    target: Optional[str] = None
    args: list[str] = field(default_factory=list)
    # For 'assert': diagnostic label; for 'input': symbolic input name.
    meta: str = ""

    def __str__(self) -> str:
        parts = []
        if self.label:
            parts.append(f"{self.label}:")
        dst = f"{self.result} = " if self.result else ""
        if self.op == "call":
            rhs = f"call {self.target}({', '.join(self.args)})"
        elif self.op == "goto":
            rhs = f"goto {self.arg2}"
        elif self.op == "if_goto":
            rhs = f"if {self.arg1} goto {self.arg2}"
        elif self.op == "if_false":
            rhs = f"if_false {self.arg1}, {self.arg2}"
        elif self.op == "if_true":
            rhs = f"if_true {self.arg1}, {self.arg2}"
        elif self.op == "param":
            rhs = f"param {self.arg1}"
        elif self.op in ("array_store", "field_store"):
            rhs = (f"field_store {self.meta}.{self.arg2} = {self.arg1}"
                   if self.op == "field_store"
                   else f"array_store {self.meta}[{self.arg2}] = {self.arg1}")
        elif self.arg2 is not None:
            rhs = f"{self.op} {self.arg1}, {self.arg2}"
        elif self.arg1 is not None:
            rhs = f"{self.op} {self.arg1}"
        elif self.meta:
            rhs = f"{self.op} {self.meta}"
        else:
            rhs = self.op
        parts.append(dst + rhs)
        return " ".join(parts)


@dataclass
class Block:
    name: str
    instrs: list[Instr] = field(default_factory=list)
    preds: list[str] = field(default_factory=list)
    succs: list[tuple[str, str]] = field(default_factory=list)  # (block, edge label)
    dom: set[str] = field(default_factory=set)
    idom: Optional[str] = None

    @property
    def leaders(self) -> set[int]:
        return {i for i, ins in enumerate(self.instrs) if ins.label}


@dataclass
class CFG:
    name: str
    blocks: dict[str, Block]
    instrs: list[Instr]
    entry: str
    exit: str
    line_map: dict[int, int] = field(default_factory=dict)  # instr idx -> source line
    dominators: dict[str, set[str]] = field(default_factory=dict)
    idom: dict[str, Optional[str]] = field(default_factory=dict)
    df: dict[str, set[str]] = field(default_factory=dict)
    index: dict[int, int] = field(default_factory=dict)  # id(Instr) -> flat index

    def __post_init__(self) -> None:
        self.index = {id(ins): i for i, ins in enumerate(self.instrs)}

    def instr(self, idx: int) -> Instr:
        return self.instrs[idx]

    def idx(self, ins: Instr) -> int:
        return self.index[id(ins)]

    def block_of(self, idx: int) -> str:
        for name, blk in self.blocks.items():
            for ins in blk.instrs:
                if ins.label and self.idx(ins) == idx:
                    return name
        raise KeyError(idx)

    def dot(self) -> str:
        lines = ["digraph CFG {"]
        for name, blk in self.blocks.items():
            body = "\\n".join(str(i).replace('"', '\\"') for i in blk.instrs)
            lines.append(f'  "{name}" [shape=box, label="{name}\\n{body}"];')
        for name, blk in self.blocks.items():
            for succ, label in blk.succs:
                lines.append(f'  "{name}" -> "{succ}" [label="{label}"];')
        lines.append("}")
        return "\n".join(lines)


class Lowerer:
    """Lower one PAL function into a flat list of TAC instructions."""

    def __init__(self, fn: Function):
        self.fn = fn
        self.instrs: list[Instr] = []
        self.tmp = 0
        self.labels = 0
        self.break_stack: list[str] = []

    def fresh(self, prefix: str = "t") -> str:
        self.tmp += 1
        return f"%{prefix}{self.tmp}"

    def label(self, prefix: str = "L") -> str:
        self.labels += 1
        return f"{prefix}{self.labels}"

    def emit(self, op: str, result=None, arg1=None, arg2=None, line: int = 0,
             label: str = "", target=None, args=None, meta: str = "") -> int:
        # Branches store their jump target in ``arg2`` (``arg1`` is the condition
        # for if_false / if_true, unused for goto); other ops keep the canonical
        # ``arg1``/``arg2`` operand order.
                # Jump targets are stored in ``arg2`` across all branch opcodes
        if op in ("goto", "if_false", "if_true") and arg2 is None:
            arg2 = arg1
            arg1 = None
        ins = Instr(op, result, arg1, arg2, line, label, target,
                    list(args) if args else [], meta)
        self.instrs.append(ins)
        return len(self.instrs) - 1

    def lower(self) -> list[Instr]:
        for p in self.fn.params:
            self.emit("param", arg1=p, line=self.fn.span.line)
        self.stmts(flatten(self.fn.body))
                # Emit an implicit return so the CFG always has a valid terminator
        self.emit("ret", line=self.fn.span.line)
        return self.instrs

    def stmts(self, body: list[Stmt]) -> None:
        for s in body:
            self.stmt(s)

    def stmt(self, s: Stmt) -> None:
        line = s.span.line
        if isinstance(s, Assign):
            val = self.expr(s.value)
                        # Emit a def for the base so dataflow observes the field write
            if s.field is not None:
                # ``base.field = val``: base expression is a variable or chain.
                base = s.target
                self.emit("field_store", arg1=val, arg2=s.field, line=line,
                          meta=base)
                self.emit("field_def", result=base, arg1=val, arg2=s.field, line=line)
            elif s.index is not None:
                idx = self.expr(s.index)
                base = s.target
                self.emit("array_store", arg1=val, arg2=idx, line=line, meta=base)
                self.emit("array_def", result=base, arg1=val, arg2=idx, line=line)
            else:
                self.emit("assign", result=s.target, arg1=val, line=line)
        elif isinstance(s, If):
            cond = self.expr(s.cond)
                        # Lower if as: false -> else label, true -> fall-through
            else_l = self.label("Lelse")
            end_l = self.label("Lend")
            self.emit("if_false", arg1=cond, arg2=else_l, line=line)
            self.stmts(s.then_body)
            self.emit("goto", arg1=end_l, line=line)
            self.emit("label", arg1=else_l, label=else_l, line=line)
            self.stmts(s.else_body)
            self.emit("label", arg1=end_l, label=end_l, line=line)
        elif isinstance(s, While):
                        # Loop header is the back-edge target; body is a separate block
            head_l = self.label("Lhead")
            body_l = self.label("Lbody")
            end_l = self.label("Lend")
            self.emit("label", arg1=head_l, label=head_l, line=line)
            cond = self.expr(s.cond)
            self.emit("if_false", arg1=cond, arg2=end_l, line=line)
            self.emit("label", arg1=body_l, label=body_l, line=line)
            self.break_stack.append(end_l)
            self.stmts(s.body)
            self.break_stack.pop()
            self.emit("goto", arg1=head_l, line=line)
            self.emit("label", arg1=end_l, label=end_l, line=line)
        elif isinstance(s, Break):
            if not self.break_stack:
                raise ValueError(f"break outside loop at line {line}")
            self.emit("goto", arg1=self.break_stack[-1], line=line)
        elif isinstance(s, Return):
            val = self.expr(s.value) if s.value is not None else None
            self.emit("ret", arg1=val, line=line)
        elif isinstance(s, Assert):
            cond = self.expr(s.cond)
            self.emit("assert", arg1=cond, line=line, meta=s.label)
        elif isinstance(s, Print):
            val = self.expr(s.value)
            self.emit("print", arg1=val, line=line)
        elif isinstance(s, ExprStmt):
            self.expr(s.value)
        else:
            raise TypeError(f"unsupported statement {s!r}")

    def expr(self, e: Expr) -> str:
        line = e.span.line
        if isinstance(e, IntLit):
            t = self.fresh("c")
            self.emit("const", result=t, arg1=e.value, line=line)
            return t
        if isinstance(e, BoolLit):
            t = self.fresh("c")
            self.emit("const", result=t, arg1=1 if e.value else 0, line=line)
            return t
        if isinstance(e, VarRef):
            return e.name
        if isinstance(e, Input):
            t = self.fresh("in")
            self.emit("input", result=t, arg1=e.name, line=line, meta=e.name)
            return t
        if isinstance(e, Unary):
            v = self.expr(e.operand)
            t = self.fresh("u")
            self.emit("not" if e.op in ("!", "not") else "neg", result=t, arg1=v, line=line)
            return t
        if isinstance(e, Binary):
            if e.op in ("&&", "and"):
                # Short-circuit conjunction: rhs only evaluated if lhs is true.
                t = self.fresh("b")
                rhs_l = self.label("Lrhs")
                end_l = self.label("Lend")
                l = self.expr(e.lhs)
                                # Short-circuit &&: default to 0, jump out if lhs is false
                self.emit("const", result=t, arg1=0, line=line)
                self.emit("if_false", arg1=l, arg2=end_l, line=line)
                self.emit("label", arg1=rhs_l, label=rhs_l, line=line)
                r = self.expr(e.rhs)
                self.emit("assign", result=t, arg1=r, line=line)
                self.emit("label", arg1=end_l, label=end_l, line=line)
                return t
            if e.op in ("||", "or"):
                t = self.fresh("b")
                rhs_l = self.label("Lrhs")
                end_l = self.label("Lend")
                l = self.expr(e.lhs)
                                # Short-circuit ||: default to 1, jump out if lhs is true
                self.emit("const", result=t, arg1=1, line=line)
                self.emit("if_true", arg1=l, arg2=end_l, line=line)
                self.emit("label", arg1=rhs_l, label=rhs_l, line=line)
                r = self.expr(e.rhs)
                self.emit("assign", result=t, arg1=r, line=line)
                self.emit("label", arg1=end_l, label=end_l, line=line)
                return t
            l = self.expr(e.lhs)
            r = self.expr(e.rhs)
            t = self.fresh("t")
            op = e.op
            self.emit(op, result=t, arg1=l, arg2=r, line=line)
            return t
        if isinstance(e, Alloc):
            size = self.expr(e.size)
            t = self.fresh("obj")
                        # ``new`` allocates an abstract object id; heap is modeled downstream
            self.emit("new", result=t, arg1=size, line=line)
            return t
        if isinstance(e, FieldLoad):
            base = self.expr(e.base)
            t = self.fresh("f")
            self.emit("field_load", result=t, arg1=base, arg2=e.field, line=line)
            return t
        if isinstance(e, ArrayLoad):
            base = self.expr(e.base)
            idx = self.expr(e.index)
            t = self.fresh("a")
            self.emit("array_load", result=t, arg1=base, arg2=idx, line=line)
            return t
        if isinstance(e, Call):
            args = [self.expr(a) for a in e.args]
            t = self.fresh("r")
            self.emit("call", result=t, target=e.name, args=args, line=line)
            return t
        raise TypeError(f"unsupported expression {e!r}")


def lower_program(prog: Program) -> dict[str, list[Instr]]:
    return {name: Lowerer(fn).lower() for name, fn in prog.functions.items()}


def build_cfg(name: str, instrs: list[Instr]) -> CFG:
    """Partition TAC into basic blocks using the three leader rules."""
    label_to_idx: dict[str, int] = {}
    for i, ins in enumerate(instrs):
        if ins.label:
            label_to_idx[ins.label] = i

    leaders = {0}
    # ``assert`` continues to the next statement on success (and aborts on
    # failure, modelled by an edge to the virtual exit), so only unconditional
    # jumps, conditional branches, and returns end a basic block.
        # ``assert`` continues on success, so it is not a basic-block terminator
    terminators = {"goto", "if_false", "if_true", "ret"}
    for i, ins in enumerate(instrs):
        if ins.label:
            leaders.add(i)
        if ins.op in ("goto", "if_false", "if_true"):
            leaders.add(label_to_idx[ins.arg2])  # type: ignore[index]
        if ins.op in terminators and i + 1 < len(instrs):
            leaders.add(i + 1)
    sorted_leaders = sorted(leaders)

    blocks: dict[str, Block] = {}
    owner: list[str] = [""] * len(instrs)
    for b, start in enumerate(sorted_leaders):
        end = sorted_leaders[b + 1] if b + 1 < len(sorted_leaders) else len(instrs)
        bname = f"B{b}"
        blk = Block(bname, instrs[start:end])
        blocks[bname] = blk
        for i in range(start, end):
            owner[i] = bname

    # Map any jump label to the block that owns it.
    label_block: dict[str, str] = {}
    for i, ins in enumerate(instrs):
        if ins.label:
            label_block[ins.label] = owner[i]

        # Virtual exit block: target of returns and failing assertions
    exit_name = f"B{len(sorted_leaders)}"
    blocks[exit_name] = Block(exit_name, [])

    for idx, bname in enumerate(blocks):
        blk = blocks[bname]
        if not blk.instrs:
            continue
        last = blk.instrs[-1]
        next_block = f"B{idx + 1}" if idx + 1 < len(blocks) else exit_name
                # The block's last instruction determines its outgoing CFG edges
        if last.op == "goto":
            blk.succs.append((label_block[last.arg2], "uncond"))  # type: ignore[index]
        elif last.op == "if_false":
            blk.succs.append((label_block[last.arg2], "false"))  # type: ignore[index]
            blk.succs.append((next_block, "true"))
        elif last.op == "if_true":
            blk.succs.append((label_block[last.arg2], "true"))  # type: ignore[index]
            blk.succs.append((next_block, "false"))
        elif last.op in ("ret", "assert"):
            blk.succs.append((exit_name, "uncond"))
            if last.op == "assert" and idx + 1 < len(blocks):
                blk.succs.append((f"B{idx + 1}", "true"))
        else:
            blk.succs.append((next_block, "uncond"))

    for bname, blk in blocks.items():
        for succ, _ in blk.succs:
            blocks[succ].preds.append(bname)

    cfg = CFG(name, blocks, instrs, "B0", exit_name)
    compute_dominators(cfg)
    return cfg


def compute_dominators(cfg: CFG) -> None:
    """Cooper-Harvey-Kennedy iterative dominator + immediate dominator + DF."""
    blocks = cfg.blocks
    order: list[str] = []
    seen: set[str] = set()

    def dfs(n: str) -> None:
        if n in seen:
            return
        seen.add(n)
        for s, _ in blocks[n].succs:
            dfs(s)
        order.append(n)

    # Prune unreachable blocks created by fall-through after unconditional
    # terminators: they cannot be reached from the entry and would otherwise
    # pollute dominators / dataflow results.
        # Prune unreachable fall-through blocks before computing dominators
    reachable: set[str] = set()
    stack = [cfg.entry]
    while stack:
        cur = stack.pop()
        if cur in reachable:
            continue
        reachable.add(cur)
        for succ, _ in cfg.blocks[cur].succs:
            stack.append(succ)
    cfg.blocks = {n: b for n, b in cfg.blocks.items() if n in reachable}
    for b in cfg.blocks.values():
        b.preds = [p for p in b.preds if p in reachable]
        b.succs = [(s, lbl) for s, lbl in b.succs if s in reachable]

    dfs(cfg.entry)
    rpo = list(reversed(order))
    dom = {n: (set(blocks.keys()) if n != cfg.entry else {cfg.entry}) for n in rpo}
    changed = True
    while changed:
        changed = False
        for n in rpo:
            if n == cfg.entry:
                continue
            preds = [p for p in blocks[n].preds if p in dom]
            if not preds:
                new = {n}
            else:
                new = set.intersection(*(dom[p] for p in preds)) | {n}
            if new != dom[n]:
                dom[n] = new
                changed = True

    dom[cfg.entry] = {cfg.entry}
        # Immediate dominator = strict dominator with the largest dominator set
    idom: dict[str, Optional[str]] = {cfg.entry: None}
    for n in rpo:
        if n == cfg.entry:
            continue
        strict = dom[n] - {n}
        # Immediate dominator is the nearest strict dominator (in the RPO
        # dominator tree, the one whose dom set is largest).
        idom[n] = max(strict, key=lambda d: (len(dom[d]), rpo.index(d))) if strict else None

        # Cytron's nearest-common-dominator query along the idom chain
    def intersects(a: str, b: str) -> str:
        """Nearest common dominator via idom chain (Cytron et al.)."""
        while a != b and a in dom and b in dom:
            while (len(dom[a]) if a in dom else 0) > (len(dom[b]) if b in dom else 0):
                nxt = idom.get(a)
                if nxt is None:
                    break
                a = nxt
            while (len(dom[b]) if b in dom else 0) > (len(dom[a]) if a in dom else 0):
                nxt = idom.get(b)
                if nxt is None:
                    break
                b = nxt
            if a == b:
                break
            na, nb = idom.get(a), idom.get(b)
            if na is None and nb is None:
                break
            if na is None:
                b = nb
            elif nb is None:
                a = na
            else:
                a, b = na, nb
        return a

    df: dict[str, set[str]] = {n: set() for n in rpo}
    for n in rpo:
        if len(blocks[n].preds) >= 2:
            for p in blocks[n].preds:
                runner = p
                stop = intersects(p, n)
                steps = 0
                while runner != stop:
                    df.setdefault(runner, set()).add(n)
                    nxt = idom.get(runner)
                    if nxt is None or steps > len(blocks):
                        break
                    runner = nxt
                    steps += 1
    cfg.dominators = dom
    cfg.idom = idom
    cfg.df = df


class ProgramIR:
    """All CFGs plus a call graph for one parsed program."""

    def __init__(self, prog: Program):
        self.prog = prog
        self.tac: dict[str, list[Instr]] = lower_program(prog)
        self.cfgs: dict[str, CFG] = {
            name: build_cfg(name, instrs) for name, instrs in self.tac.items()
        }
        self.callers: dict[str, set[str]] = {name: set() for name in prog.order}
        self.callees: dict[str, set[str]] = {name: set() for name in prog.order}
        self.call_sites: dict[str, list[Instr]] = {name: [] for name in prog.order}
        for name, instrs in self.tac.items():
            for ins in instrs:
                if ins.op == "call" and ins.target in self.cfgs:
                    # Build the call graph for interprocedural / DOT export
                    self.callers[ins.target].add(name)
                    self.callees[name].add(ins.target)
                    self.call_sites[name].append(ins)

    def reachable_from_main(self) -> set[str]:
        seen = {"main"}
        work = ["main"]
        while work:
            cur = work.pop()
            for nxt in self.callees.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    work.append(nxt)
        return seen

    def dot_callgraph(self) -> str:
        lines = ["digraph CallGraph {"]
        for fn, cs in self.callees.items():
            for c in sorted(cs):
                lines.append(f'  "{fn}" -> "{c}";')
        lines.append("}")
        return "\n".join(lines)
