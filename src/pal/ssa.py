"""SSA construction: dominance frontier phi placement and variable renaming.

Uses the classic Cytron et al. algorithm:
  1. Compute dominator tree and dominance frontier DF+ (in ``pal.ir``).
  2. Insert φ functions at iterated dominance frontier of each definition site.
  3. Rename variables in dominator-tree preorder using a stack per variable.

SSA makes every variable have a single static definition, so flow-insensitive
propagation on SSA equals flow-sensitive propagation on the original CFG.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .ir import CFG, Instr
from .dataflow import DEF_OPS, LiveVariables, all_vars


@dataclass
class Phi:
    var: str
    name: str
    block: str
    incoming: dict[str, str] = field(default_factory=dict)  # pred block -> SSA name

    def __str__(self) -> str:
        args = ", ".join(f"{p}:{v}" for p, v in sorted(self.incoming.items()))
        return f"{self.name} = φ({args})"


@dataclass
class SSAResult:
    cfg: CFG
    phis: dict[str, list[Phi]] = field(default_factory=dict)
    counts: dict[str, int] = field(default_factory=dict)

    def table(self) -> str:
        lines = [f"=== SSA construction (DF+ phi placement + dominator renaming) ==="]
        lines.append("  dominance frontiers: " + ", ".join(
            f"{b}:{{{', '.join(sorted(df))}}}" for b, df in sorted(self.cfg.df.items()) if df))
        return "\n".join(lines + [pretty(self)])


def build_ssa(cfg: CFG) -> SSAResult:
    """Construct SSA form for one CFG (mutates ``cfg`` instructions in place)."""
    def_blocks: dict[str, set[str]] = {v: set() for v in all_vars(cfg)}
    for b, blk in cfg.blocks.items():
        for ins in blk.instrs:
            if ins.result and ins.op in DEF_OPS:
                def_blocks.setdefault(ins.result, set()).add(b)

    # Iterated dominance frontier DF+ for each variable's definition blocks,
    # pruned to variables actually live-in at the frontier block (Cytron et al.).
        # Pruned SSA: insert φ only where the variable is live-in
    live_in = LiveVariables(cfg).run().IN
    phi_vars: dict[str, set[str]] = {v: set() for v in def_blocks}
    for var, defs in def_blocks.items():
            # Iterated dominance frontier (DF+) via a fixed-point worklist
        work = list(defs)
        seen = set(defs)
        while work:
            x = work.pop()
            for y in cfg.df.get(x, set()):
                if y not in seen:
                    seen.add(y)
                    if var in live_in.get(y, set()):
                        phi_vars[var].add(y)
                    work.append(y)

    phis: dict[str, list[Phi]] = {b: [] for b in cfg.blocks}
    for var, blocks in phi_vars.items():
        for b in sorted(blocks):
            phis[b].append(Phi(var=var, name="", block=b))

    counts: dict[str, int] = {}
    stacks: dict[str, list[str]] = {v: [] for v in def_blocks}

    def new_name(var: str) -> str:
        counts[var] = counts.get(var, 0) + 1
        name = f"{var}_{counts[var]}"
                # Per-variable renaming stack: push on def, read top on use, pop on exit
        stacks.setdefault(var, []).append(name)
        return name

    def lookup(var: object) -> object:
        if isinstance(var, str) and stacks.get(var):
            return stacks[var][-1]
        return var

        # Rename in dominator-tree preorder so all defs dominate their uses
    children: dict[str, list[str]] = {b: [] for b in cfg.blocks}
    for b, d in cfg.idom.items():
        if d is not None and d in children:
            children[d].append(b)

    def rename_block(b: str) -> None:
        pushed: list[str] = []
        for phi in phis.get(b, []):
            phi.name = new_name(phi.var)
            pushed.append(phi.var)
        for ins in cfg.blocks[b].instrs:
            if ins.op == "label":
                continue
            ins.arg1 = lookup(ins.arg1)
            ins.arg2 = lookup(ins.arg2)
            if ins.args:
                ins.args = [lookup(a) for a in ins.args]
            if ins.result and ins.op in DEF_OPS:
                new = new_name(ins.result)
                pushed.append(ins.result)
                ins.result = new
                # Fill φ incoming values when visiting each predecessor
        for succ, _ in cfg.blocks[b].succs:
            for phi in phis.get(succ, []):
                phi.incoming[b] = lookup(phi.var)
        for child in children.get(b, []):
            rename_block(child)
        for v in reversed(pushed):
            stacks[v].pop()

    rename_block(cfg.entry)
    return SSAResult(cfg, phis, counts)


def pretty(result: SSAResult) -> str:
    """Human-readable SSA listing including φ nodes."""
    cfg = result.cfg
    lines = [f"=== SSA IR for {cfg.name} ==="]
    for b, blk in cfg.blocks.items():
        lines.append(f"{b}:")
        for phi in result.phis.get(b, []):
            lines.append(f"  {phi}")
        for ins in blk.instrs:
            if ins.op != "label":
                lines.append(f"  {ins}")
    return "\n".join(lines)
