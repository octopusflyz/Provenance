"""Andersen inclusion-based pointer analysis for PAL.

The solver collects four kinds of constraints over pointer variables and
abstract heap locations:

  ``a = &b``    address-of       ->  o_b ∈ pts(a)          (base of b)
  ``a = b``     copy             ->  pts(b) ⊆ pts(a)
  ``a = *b``    load             ->  ∀ o ∈ pts(b): pts(o.f) ⊆ pts(a)
  ``*a = b``    store            ->  ∀ o ∈ pts(a): pts(b) ⊆ pts(o.f)

Field-sensitive heap locations are pairs ``(object_id, field_name)``.
The solver iterates all constraints to the least fixed point (monotone
inclusion over a finite powerset lattice). Results are also consumed by
the symbolic executor and the fault localizer to resolve aliasing.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable

from .ir import CFG, Instr, ProgramIR

# Andersen's four inclusion constraint kinds
ADDR = "addr"    # dst = &src
COPY = "copy"    # dst = src
LOAD = "load"    # dst = *src
STORE = "store"  # *dst = src

WILDCARD = "*"


@dataclass(frozen=True)
class Constraint:
    kind: str
    dst: str
    src: str
    field: str = WILDCARD
    line: int = 0

    def __str__(self) -> str:
        f = f".{self.field}" if self.field != WILDCARD else ""
        return {
            ADDR: f"{self.dst} = &{self.src}",
            COPY: f"{self.dst} = {self.src}",
            LOAD: f"{self.dst} = *{self.src}{f}",
            STORE: f"*{self.dst}{f} = {self.src}",
        }[self.kind]


@dataclass
class PointerResult:
    """Points-to sets for variables and abstract heap locations."""
    pts: dict[str, set[str]] = field(default_factory=dict)
    constraints: list[Constraint] = field(default_factory=list)
    iterations: int = 0

    def of(self, name: str) -> set[str]:
        return self.pts.get(name, set())

    def aliases(self, a: str, b: str) -> bool:
        """May-alias relation: two pointers may refer to the same location."""
        pa, pb = self.of(a), self.of(b)
        return bool(pa & pb) or (a == b and bool(pa))

    def table(self) -> str:
        lines = [f"=== Andersen pointer analysis ({len(self.constraints)} constraints, "
                 f"{self.iterations} iterations) ==="]
        for name in sorted(self.pts):
            if self.pts[name]:
                lines.append(f"  pts({name}) = {{{', '.join(sorted(self.pts[name]))}}}")
        return "\n".join(lines)


class AndersenSolver:
    """Fixed-point inclusion constraint solver (Andersen, PLDI 1994)."""

    def __init__(self, constraints: Iterable[Constraint], field_sensitive: bool = True,
                 stores: Iterable[Constraint] = (), addrof: dict[str, str] | None = None):
        self.constraints = list(constraints)
        self.stores = list(stores)  # (base_var, cell_field, value_var)
        self.addrof = dict(addrof or {})
        self.field_sensitive = field_sensitive
        self.pts: dict[str, set[str]] = {}

    def points_to(self, name: str) -> set[str]:
        return self.pts.setdefault(name, set())

        # Field-sensitive heap cells; arrays share the wildcard field
    def heap_cell(self, base: str, field: str) -> str:
        return f"({base}.{field})" if self.field_sensitive and field != WILDCARD else f"({base}.*)"

    def solve(self) -> PointerResult:
        """Iterate until no points-to set grows (finite-height lattice)."""
        self.pts = {}
        for c in self.constraints:
            self.points_to(c.dst)
            self.points_to(c.src)
        for base_var, field, val_var in self.stores:
            self.points_to(base_var)
            self.points_to(val_var)
        for var, obj in self.addrof.items():
            self.points_to(var).add(obj)
                # Monotone inclusion over a finite powerset lattice ⇒ least fixed point
        changed = True
        iters = 0
        while changed:
            changed = False
            for c in self.constraints:
                if c.kind == ADDR:
                    # ``dst = &src``: the base object of src flows into dst.
                    target = f"obj({c.src})"
                    if target not in self.points_to(c.dst):
                        self.points_to(c.dst).add(target)
                        changed = True
                elif c.kind == COPY:
                    src_pts, dst_pts = self.points_to(c.src), self.points_to(c.dst)
                    if src_pts - dst_pts:
                        dst_pts.update(src_pts)
                        changed = True
                elif c.kind == LOAD:
                    for base in list(self.points_to(c.src)):
                        if not base.startswith("obj("):
                            continue
                        cell = self.heap_cell(base, c.field)
                        cell_pts, dst_pts = self.points_to(cell), self.points_to(c.dst)
                        if cell_pts - dst_pts:
                            dst_pts.update(cell_pts)
                            changed = True
                elif c.kind == STORE:
                    for base in list(self.points_to(c.dst)):
                        if not base.startswith("obj("):
                            continue
                        cell = self.heap_cell(base, c.field)
                        src_pts, cell_pts = self.points_to(c.src), self.points_to(cell)
                        if src_pts - cell_pts:
                            cell_pts.update(src_pts)
                            changed = True
            iters += 1
            # Dynamic store edges: *base.field = val, resolved by current pts(base).
            for base_var, field, val_var in self.stores:
                for base in list(self.points_to(base_var)):
                    if not base.startswith("obj("):
                        continue
                    cell = self.heap_cell(base, field)
                    cell_pts, src_pts = self.points_to(cell), self.points_to(val_var)
                    if src_pts - cell_pts:
                        cell_pts.update(src_pts)
                        changed = True
        return PointerResult(dict(self.pts), self.constraints, iters)


def constraints_from_instrs(instrs: Iterable[Instr]) -> list[Constraint]:
    """Extract the four Andersen constraints from TAC instructions.

    PAL scalar variables are values; pointer-ness is inferred from usage:
      ``x = &y`` / ``new``      -> address-of a fresh object or variable base
      ``x = y``                 -> copy
      ``x = y.f`` / ``x = y[i]``-> load from field
      ``x.f = y`` / ``x[i] = y``-> store to field
    ``&y`` is represented by passing the address-of variable into a ``&``
    unary instruction in TAC when ``&`` appears in source.
    """
    out: list[Constraint] = []
    for ins in instrs:
        op = ins.op
        if op == "addr":
            # result = &arg1
            out.append(Constraint(ADDR, ins.result, ins.arg1, line=ins.line))
        elif op == "new":
            # new creates a fresh abstract heap object named after its temp.
            out.append(Constraint(ADDR, ins.result, ins.result, line=ins.line))
        elif op == "assign":
            if ins.result:
                out.append(Constraint(COPY, ins.result, ins.arg1, line=ins.line))
        elif op == "param":
            # Formal parameter aliases its actual at the call boundary.
            out.append(Constraint(COPY, ins.arg1, ins.arg1, line=ins.line))
        elif op == "field_load":
            out.append(Constraint(LOAD, ins.result, ins.arg1, ins.arg2, ins.line))
        elif op == "array_load":
            out.append(Constraint(LOAD, ins.result, ins.arg1, WILDCARD, ins.line))
        elif op in ("field_store", "array_store"):
            # Store constraints are emitted after address-of cells are known;
            # see AndersenSolver.solve_with_stores().
            pass
    return out


class InterproceduralPointerAnalysis:
    """Context-insensitive whole-program pointer analysis with call propagation.

    Builds one shared constraint system for all functions, wiring each call
    site's actual argument to the callee's formal parameter (and return value
    back to the call's result). ``k=0`` is context-insensitive (may "串流"
    across call sites); ``k>=1`` clones callee constraints per distinct
    call-string of length k (k-limited callsite sensitivity).
    """

    def __init__(self, program: ProgramIR, k: int = 0,
                 field_sensitive: bool = True):
        self.program = program
        self.k = k
        self.field_sensitive = field_sensitive
        self.constraints: list[Constraint] = []
        self.stores: list[tuple[str, str, str]] = []
        self.addrof: dict[str, str] = {}  # qualified var -> base object
        self.context_map: dict[tuple[str, tuple[str, ...]], str] = {}

    def _context_name(self, fn: str, ctx: tuple[str, ...]) -> str:
        if self.k == 0 or not ctx:
            return fn
        key = (fn, ctx[-self.k:])
        if key not in self.context_map:
            suffix = "_".join(c.replace(":", "@") for c in key[1])
            self.context_map[key] = f"{fn}<{suffix}>"
        return self.context_map[key]

    def _qualify(self, var: str, cname: str) -> str:
        return f"{cname}:{var}" if cname != var else var

    def solve(self) -> PointerResult:
        # Collect call sites per function.
        sites: dict[str, list[Instr]] = {n: [] for n in self.program.cfgs}
        for fn, instrs in self.program.tac.items():
            for ins in instrs:
                if ins.op == "call" and ins.target in self.program.cfgs:
                    sites.setdefault(fn, []).append(ins)

        initial = self.k == 0
        work = [("main", ())]
        visited: set[tuple[str, tuple[str, ...]]] = set()

        while work:
            fn, ctx = work.pop()
            key = (fn, ctx)
            if key in visited:
                continue
            visited.add(key)
            cname = self._context_name(fn, ctx)
            if not initial and cname == fn:
                pass  # context-insensitive root
            for c in constraints_from_instrs(self.program.tac[fn]):
                if c.kind == ADDR:
                    if c.src == c.dst:  # ``new``: the temp itself is the object
                        self.addrof[self._qualify(c.dst, cname)] = \
                            f"obj({self._qualify(c.dst, cname)})"
                    else:  # ``&var``: base object of var
                        obj = f"obj({self._qualify(c.src, cname)})"
                        self.addrof[self._qualify(c.dst, cname)] = obj
                        self.addrof[self._qualify(c.src, cname)] = obj
                    continue
                out_name = self._qualify(c.dst, cname)
                in_name = self._qualify(c.src, cname)
                self.constraints.append(
                    Constraint(c.kind, out_name, in_name, c.field, c.line))
            for ins in self.program.tac[fn]:
                if ins.op in ("field_store", "array_store"):
                    fld = ins.arg2 if ins.op == "field_store" else WILDCARD
                    self.stores.append((self._qualify(ins.meta, cname), fld,
                                        self._qualify(ins.arg1, cname)))
            for ins in sites.get(fn, []):
                callee = ins.target
                # k=0 shares one formal binding across call sites (context-insensitive)
                next_ctx = ctx + (f"{fn}@{ins.line}",)
                cn = self._context_name(callee, next_ctx)
                params = self.program.prog.get(callee).params
                for formal, actual in zip(params, ins.args):
                    # Actual -> formal argument propagation (copy constraint)
                    self.constraints.append(Constraint(
                        COPY, self._qualify(formal, cn), self._qualify(actual, cname),
                        line=ins.line))
                if ins.result:
                    # Return value propagation is handled by ``ret`` constraints.
                    # Return value flows via @ret@fn back to the call site
                    self.constraints.append(Constraint(
                        COPY, self._qualify(ins.result, cname),
                        self._qualify(f"@ret@{callee}", cn), line=ins.line))
                if (callee, next_ctx) not in visited:
                    work.append((callee, next_ctx))
            # Return statements: propagate returned variable to @ret@fn.
            for ins in self.program.tac[fn]:
                if ins.op == "ret" and isinstance(ins.arg1, str):
                    self.constraints.append(Constraint(
                        COPY, self._qualify(f"@ret@{fn}", cname),
                        self._qualify(ins.arg1, cname), line=ins.line))

        # Deduplicate identical constraints before solving.
        uniq = list(dict.fromkeys(self.constraints))
        self.constraints = uniq
        solver = AndersenSolver(uniq, self.field_sensitive, self.stores, self.addrof)
        return solver.solve()
