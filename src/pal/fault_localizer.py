"""Program slicing (PDG), spectra-based fault localization and delta debugging.

Combines three course topics from the "fault localization & testing" unit:
  * Program Dependence Graph (data + control dependence) and backward slicing
    from a failing assertion;
  * Spectra-based fault localization: coverage matrix, aef/anf/aep/anp,
    Ochiai and Tarantula suspicion scores;
  * ddmin delta debugging: minimize a failing input while preserving failure.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Callable

from .ir import CFG, Instr, ProgramIR
from .dataflow import def_of, uses


# ---------------------------------------------------------------------------
# Program Dependence Graph (PDG) and slicing
# ---------------------------------------------------------------------------

@dataclass
class PDG:
    nodes: list[tuple[str, int]] = field(default_factory=list)
    data_edges: set[tuple[tuple[str, int], tuple[str, int]]] = field(default_factory=set)
    ctrl_edges: set[tuple[tuple[str, int], tuple[str, int]]] = field(default_factory=set)

    def all_edges(self) -> set[tuple[tuple[str, int], tuple[str, int]]]:
        return self.data_edges | self.ctrl_edges

    def backward_slice(self, criterion: tuple[str, int]) -> set[tuple[str, int]]:
        rev: dict[tuple[str, int], set[tuple[str, int]]] = {}
        for src, dst in self.all_edges():
                        # Backward slice = reverse reachability over PDG edges
            rev.setdefault(dst, set()).add(src)
        seen = {criterion}
        work = [criterion]
        while work:
            n = work.pop()
            for p in rev.get(n, ()):  # type: ignore[arg-type]
                if p not in seen:
                    seen.add(p)
                    work.append(p)
        return seen

    def dot(self) -> str:
        lines = ["digraph PDG {"]
        for n in self.nodes:
            lines.append(f'  "{n[0]}:{n[1]}" [label="{n[0]}:{n[1]}"];')
        for s, t in self.data_edges:
            lines.append(f'  "{s[0]}:{s[1]}" -> "{t[0]}:{t[1]}" [color=blue];')
        for s, t in self.ctrl_edges:
            lines.append(f'  "{s[0]}:{s[1]}" -> "{t[0]}:{t[1]}" [color=red, style=dashed];')
        lines.append("}")
        return "\n".join(lines)


def last_non_label(instrs: list[Instr]) -> Instr | None:
    for ins in reversed(instrs):
        if ins.op != "label":
            return ins
    return None


def _post_dominators(cfg: CFG) -> dict[str, str | None]:
    """Immediate post-dominators on the reverse CFG (virtual exit = cfg.exit)."""
    all_nodes = set(cfg.blocks)
    preds = {b: [s for s, _ in cfg.blocks[b].succs] for b in all_nodes}
    exit_node = cfg.exit
    pdom = {n: set(all_nodes) if n != exit_node else {exit_node} for n in all_nodes}
    changed = True
    while changed:
        changed = False
        for n in all_nodes:
            if n == exit_node:
                continue
            ps = [q for q in preds[n] if q in all_nodes]
            new = set.intersection(*(pdom[q] for q in ps)) | {n} if ps else {n}
            if new != pdom[n]:
                pdom[n] = new
                changed = True
    ipdom: dict[str, str | None] = {exit_node: None}
    for n in all_nodes:
        if n == exit_node:
            continue
        strict = pdom[n] - {n}
        ipdom[n] = max(strict, key=lambda d: len(pdom[d])) if strict else None
    return ipdom


def build_pdg(cfg: CFG) -> PDG:
    """Build intra-procedural PDG over TAC instruction nodes ``(fn, tac_idx)``."""
    g = PDG()
    by_idx: dict[int, tuple[str, int]] = {}
    owner: dict[int, str] = {}
    for b, blk in cfg.blocks.items():
        for ins in blk.instrs:
            if ins.op == "label":
                continue
            idx = cfg.idx(ins)
            node = (cfg.name, idx)
            by_idx[idx] = node
            owner[idx] = b
            g.nodes.append(node)

    # Data dependence via reaching definitions: a definition d of variable v
    # reaches use u at node n iff d ∈ IN[block(n)] (or earlier in same block)
    # and v ∈ uses(u). This is the classical data dependence relation.
    from .dataflow import ReachingDefinitions
    rd = ReachingDefinitions(cfg).run()
    for use_idx, use_node in sorted(by_idx.items()):
        bname = owner[use_idx]
        needed = uses(cfg.instrs[use_idx])
        if not needed:
            continue
                # Combine block-entry reaching definitions with earlier defs in this block
        reaching = set(rd.IN[bname])
        for ins in cfg.blocks[bname].instrs:
            i = cfg.idx(ins)
            if i >= use_idx:
                break
            d = def_of(ins)
            if d is not None:
                reaching = {x for x in reaching if x[0] != d[0]}
                reaching.add(d)
        for def_idx, def_node in sorted(by_idx.items()):
            if def_idx >= use_idx:
                continue
            d = def_of(cfg.instrs[def_idx])
            if d is not None and d[0] in needed and d in reaching:
                g.data_edges.add((def_node, use_node))

    # Control dependence via post-dominance frontier: node y is control-
    # dependent on branch x iff y ∈ PDF(x). Stop at the branch's immediate
    # post-dominator (which for early returns is the virtual exit B_exit).
    ipdom = _post_dominators(cfg)
    for b, blk in cfg.blocks.items():
        branch = last_non_label(blk.instrs)
        if branch is None or branch.op not in ("if_false", "if_true"):
            continue
        bidx = cfg.idx(branch)
        bnode = by_idx.get(bidx)
        if bnode is None:
            continue
                # Stop at the branch's immediate post-dominator (handles early returns)
        stop = ipdom.get(b)
        for s, edge in blk.succs:
            runner = s
            steps = 0
            while runner != stop and runner in cfg.blocks and steps <= len(cfg.blocks):
                for ins in cfg.blocks[runner].instrs:
                    n = by_idx.get(cfg.idx(ins))
                    if n is not None:
                        g.ctrl_edges.add((bnode, n))
                nxt = ipdom.get(runner)
                if nxt is None or nxt == runner:
                    break
                runner = nxt
                steps += 1
    return g


def build_program_pdg(pir: ProgramIR) -> dict[str, PDG]:
    return {name: build_pdg(cfg) for name, cfg in pir.cfgs.items()}


# ---------------------------------------------------------------------------
# Spectra-based fault localization (SBFL)
# ---------------------------------------------------------------------------

@dataclass
class Spectra:
    """Coverage matrix for ``n`` program statements across ``m`` test runs."""
    statements: list[tuple[str, int]]       # (function, source line)
    covered: list[set[tuple[str, int]]]     # per test: covered statements
    passed: list[bool]                      # per test: True if passing

    @property
    def n_pass(self) -> int:
        return sum(1 for p in self.passed if p)

    @property
    def n_fail(self) -> int:
        return sum(1 for p in self.passed if not p)

    def counts(self, stmt: tuple[str, int]) -> tuple[int, int, int, int]:
        """Return ``(aef, anf, aep, anp)`` for one statement."""
        aef = anf = aep = anp = 0
        for cov, ok in zip(self.covered, self.passed):
            hit = stmt in cov
            if ok:
                if hit:
                    aep += 1
                else:
                    anp += 1
            else:
                if hit:
                    aef += 1
                else:
                    anf += 1
        return aef, anf, aep, anp

    @staticmethod
    def ochiai(aef: int, anf: int, aep: int, anp: int) -> float:
                # Ochiai: aef / sqrt((aef + anf) * (aef + aep))
        denom = math.sqrt((aef + anf) * (aef + aep))
        return aef / denom if denom > 0 else 0.0

    @staticmethod
    def tarantula(aef: int, anf: int, aep: int, anp: int) -> float:
        nf = aef + anf
        np_ = aep + anp
                # Tarantula: failed-hit ratio normalized by passed-hit ratio
        failed = aef / nf if nf else 0.0
        passed = aep / np_ if np_ else 0.0
        return failed / (failed + passed) if (failed + passed) > 0 else 0.0

    def rank(self, formula: str = "ochiai") -> list[dict]:
        fn = {"ochiai": self.ochiai, "tarantula": self.tarantula}[formula]
        rows = []
        for s in self.statements:
            aef, anf, aep, anp = self.counts(s)
            rows.append({
                "location": s, "aef": aef, "anf": anf, "aep": aep, "anp": anp,
                "score": fn(aef, anf, aep, anp),
            })
        rows.sort(key=lambda r: -r["score"])
        for i, r in enumerate(rows, 1):
            r["rank"] = i
        return rows

    def table(self) -> str:
        lines = [f"=== SBFL spectra: {len(self.statements)} statements, "
                 f"{self.n_pass} passed / {self.n_fail} failed ==="]
        lines.append("  rank  loc              aef anf aep anp   Ochiai  Tarantula")
        for r in self.rank("ochiai"):
            t = self.tarantula(r["aef"], r["anf"], r["aep"], r["anp"])
            lines.append(f"  {r['rank']:>4}  {str(r['location']):<15} "
                         f"{r['aef']:>3} {r['anf']:>3} {r['aep']:>3} {r['anp']:>3} "
                         f"  {r['score']:.4f}   {t:.4f}")
        return "\n".join(lines)


def build_spectra(pir: ProgramIR, inputs: list[dict[str, int]],
                  oracle: Callable[[dict[str, int]], bool] | None = None
                  ) -> Spectra:
    """Collect coverage from PAL concrete runs, with assertion failures as bugs."""
    from .symbolic import ConcolicTester
    tester = ConcolicTester(pir, max_steps=3000)
    stmts: list[tuple[str, int]] = []
    for fn, instrs in pir.tac.items():
        for ins in instrs:
            loc = (fn, ins.line)
            if loc not in stmts:
                stmts.append(loc)
    covs: list[set[tuple[str, int]]] = []
    passed: list[bool] = []
    for inp in inputs:
        bugs, _, covered = tester.concrete_run(inp)
        lines = {(fn, pir.tac[fn][pc].line) for fn, pc in covered
                 if pc < len(pir.tac[fn])}
        covs.append(lines)
        ok = (not bugs) if oracle is None else oracle(inp)
        passed.append(ok)
    return Spectra(stmts, covs, passed)


# ---------------------------------------------------------------------------
# Delta debugging: ddmin
# ---------------------------------------------------------------------------

def ddmin(candidate: list, test: Callable[[list], bool]) -> list:
    """Zeller's ddmin: minimize a failing input while ``test`` stays True.

    Returns a 1-minimal subset of ``candidate`` (deleting any single element
    makes ``test`` False), or ``[]`` if no failing subset exists.
    """
    if test(candidate):
        n = 2
        current = list(candidate)
        while len(current) >= 2:
            chunk = max(1, len(current) // n)
            # ddmin: first try retaining each individual 1/n chunk
            chunks = [current[i:i + chunk] for i in range(0, len(current), chunk)]
            reduced = None
            for c in chunks:
                                # ddmin: first try retaining each individual 1/n chunk
                if test(c):
                    reduced = c
                    n = 2
                    break
            if reduced is None:
                for i in range(len(chunks)):
                    complement = [x for j, c in enumerate(chunks) if j != i for x in c]
                    if test(complement):
                        reduced = complement
                        n = max(n - 1, 2)
                        break
            if reduced is None:
                if n >= len(current):
                    break
                n = min(len(current), n * 2)
            else:
                current = reduced
        return current
    return []
