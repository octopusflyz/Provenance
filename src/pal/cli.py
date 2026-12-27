"""Provenance - a teaching-oriented multi-stage program analysis workbench.

Usage:
    python3 -m pal.cli analyze demos/loop_invariants.pal --all
    python3 -m pal.cli analyze demos/loop_invariants.pal --interval --sign
    python3 -m pal.cli symbolic demos/buggy_guard.pal
    python3 -m pal.cli concolic demos/buggy_guard.pal
    python3 -m pal.cli sbfl demos/buggy_guard.pal --inputs -3,-2,-1,0,1,2,3
    python3 -m pal.cli ddmin demos/buggy_guard.pal --inputs -3,-2,-1,0,1,2,3
    python3 -m pal.cli demo-suite
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .syntax import parse, ParseError
from .ir import ProgramIR, Instr
from .dataflow import (SignAnalysis, ReachingDefinitions, AvailableExpressions,
                       LiveVariables, VeryBusyExpressions, IntervalAnalysis)
from .pointer import InterproceduralPointerAnalysis, AndersenSolver
from .ssa import build_ssa, pretty as ssa_pretty
from .symbolic import SymbolicExecutor, ConcolicTester
from .fault_localizer import build_pdg, build_spectra, ddmin


def tac_table(pir: ProgramIR) -> str:
    lines = [f"=== TAC & CFG summary ({len(pir.cfgs)} functions) ===",
             "  call graph: " + (", ".join(
                 f"{a}->{b}" for a, cs in sorted(pir.callees.items()) for b in sorted(cs)) or "∅")]
    for name, cfg in pir.cfgs.items():
        lines.append(f"\n-- function {name} --")
        lines.append("  " + "\n  ".join(f"{i:>3}: {ins}" for i, ins in enumerate(cfg.instrs)))
        lines.append("  basic blocks: " + ", ".join(
            f"{b}[{' '.join(sorted(blk.instrs[0].label for blk in [blk] if blk.instrs and blk.instrs[0].label))}]"
            for b, blk in cfg.blocks.items()))
        lines.append("  edges: " + ", ".join(
            f"{b}->{s}({lbl})" for b, blk in cfg.blocks.items() for s, lbl in blk.succs))
        lines.append("  dominators: " + ", ".join(
            f"{b}:{{{','.join(sorted(d))}}}" for b, d in cfg.dominators.items()))
        lines.append("  DF+: " + ", ".join(
            f"{b}:{{{','.join(sorted(df))}}}" for b, df in cfg.df.items() if df))
    return "\n".join(lines)


def report(pir: ProgramIR, *, tac: bool = False, sign: bool = False,
           reaching: bool = False, available: bool = False, live: bool = False,
           busy: bool = False, interval: bool = False, pointer: int | None = None,
           ssa: bool = False, symbolic: bool = False, concolic: bool = False,
           sbfl: bool = False, slice_from: int | None = None,
           inputs: list[int] | None = None, all_: bool = False) -> str:
    out: list[str] = [f"# Provenance analysis report: {len(pir.cfgs)} functions"]
        # --all: enable the complete analysis pipeline for demonstrations
    if all_:
        tac = sign = reaching = available = live = busy = interval = True
        pointer = 0
        ssa = symbolic = concolic = sbfl = True
    if tac:
        out.append(tac_table(pir))
    for name, cfg in pir.cfgs.items():
        if sign:
            r = SignAnalysis(cfg).run()
            out.append(f"\n## Sign analysis [{name}]\n" + r.table(cfg,
                       lambda s: "{" + ", ".join(
                           f"{k}:{v}" for k, v in sorted(s.items())
                           if not k.startswith("%")) + "}"))
        if reaching:
            r = ReachingDefinitions(cfg).run()
            out.append(f"\n## Reaching definitions [{name}]\n" + r.table(cfg,
                       lambda s: ", ".join(ReachingDefinitions(cfg).format_def(d)
                                           for d in sorted(s, key=lambda d: ReachingDefinitions(cfg).idx[d[1]]))))
        if available:
            r = AvailableExpressions(cfg).run()
            out.append(f"\n## Available expressions [{name}]\n" + r.table(cfg,
                       lambda s: "{" + ", ".join(sorted(map(str, s))) + "}"))
        if live:
            r = LiveVariables(cfg).run()
            out.append(f"\n## Live variables [{name}]\n" + r.table(cfg,
                       lambda s: "{" + ", ".join(sorted(s)) + "}"))
        if busy:
            r = VeryBusyExpressions(cfg).run()
            out.append(f"\n## Very busy expressions [{name}]\n" + r.table(cfg,
                       lambda s: "{" + ", ".join(sorted(map(str, s))) + "}"))
        if interval:
            out.append(f"\n## Interval analysis [{name}]\n" + IntervalAnalysis(cfg).run().table(cfg))
        if ssa:
                        # SSA renaming mutates TAC in place; operate on a copy
            from copy import deepcopy
            cfg_copy = deepcopy(cfg)
            out.append("\n## SSA form [" + name + "]\n" + ssa_pretty(build_ssa(cfg_copy)))
    if pointer is not None:
        out.append(f"\n## Andersen pointer analysis (k={pointer})\n" +
                   InterproceduralPointerAnalysis(pir, k=pointer).solve().table())
    if slice_from is not None:
        out.append("\n## Backward program slice")
        for name, cfg in pir.cfgs.items():
            pdg = build_pdg(cfg)
            crit = (name, slice_from)
            if crit in pdg.nodes:
                sl = pdg.backward_slice(crit)
                out.append(f"  [{name}] criterion {crit}, slice {len(sl)}/{len(pdg.nodes)} TAC nodes:")
                for fn, idx in sorted(sl):
                    out.append(f"    {fn}:{idx}: {cfg.instrs[idx]}")
    ptr = InterproceduralPointerAnalysis(pir, k=0).solve() if (symbolic or concolic) else None
    if symbolic:
        out.append("\n## Symbolic execution (Z3)\n" +
                   SymbolicExecutor(pir, pointer=ptr, max_paths=100, max_steps=400).run().table())
    if concolic:
        out.append("\n## Concolic / EGT testing\n" +
                   ConcolicTester(pir, max_iterations=40).run().table())
    if sbfl:
        ins = [{"seed#0": v} for v in (inputs or list(range(-5, 15)))]
        out.append("\n## Spectra-based fault localization\n" +
                   build_spectra(pir, ins).table())
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m pal.cli",
                                 description="Provenance: multi-stage program analysis workbench")
    sub = ap.add_subparsers(dest="cmd", required=True)

    a = sub.add_parser("analyze", help="run static/dynamic analyses on a PAL source file")
    a.add_argument("file", type=Path)
    a.add_argument("--all", action="store_true", help="run the full pipeline")
    a.add_argument("--tac", action="store_true")
    a.add_argument("--sign", action="store_true")
    a.add_argument("--reaching", action="store_true")
    a.add_argument("--available", action="store_true")
    a.add_argument("--live", action="store_true")
    a.add_argument("--busy", action="store_true")
    a.add_argument("--interval", action="store_true")
    a.add_argument("--pointer", type=int, default=None, metavar="K",
                   help="Andersen pointer analysis with k-callsite context sensitivity")
    a.add_argument("--ssa", action="store_true")
    a.add_argument("--symbolic", action="store_true")
    a.add_argument("--concolic", action="store_true")
    a.add_argument("--sbfl", action="store_true")
    a.add_argument("--slice", type=int, default=None, metavar="TAC_IDX",
                   help="backward slice from (main, TAC_IDX)")
    a.add_argument("--inputs", type=str, default=None,
                   help="comma-separated integer seed inputs for SBFL")
    a.add_argument("--dot", action="store_true", help="emit Graphviz DOT for CFG and call graph")
    a.add_argument("--json", action="store_true", help="emit machine-readable summary JSON")

    sub.add_parser("demo-suite", help="run the built-in demonstration suite")

    args = ap.parse_args(argv)
    if args.cmd == "demo-suite":
        return run_demo_suite()

    try:
        src = args.file.read_text(encoding="utf-8")
        pir = ProgramIR(parse(src))
    except (OSError, ParseError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2

    if args.dot:
        for name, cfg in pir.cfgs.items():
            print(f"// CFG {name}\n{cfg.dot()}")
        print(f"// Call graph\n{pir.dot_callgraph()}")
        return 0
    if args.json:
        summary = {
            "functions": list(pir.cfgs),
            "call_graph": {k: sorted(v) for k, v in pir.callees.items()},
            "tac": {k: [str(i) for i in v] for k, v in pir.tac.items()},
            "cfg": {k: {
                "blocks": list(cfg.blocks),
                "edges": [[b, s, lbl] for b, blk in cfg.blocks.items() for s, lbl in blk.succs],
                "dominators": {b: sorted(d) for b, d in cfg.dominators.items()},
                "df": {b: sorted(d) for b, d in cfg.df.items()},
            } for k, cfg in pir.cfgs.items()},
            "interval_assert_checks": {k: IntervalAnalysis(cfg).run().assert_checks(cfg)
                                       for k, cfg in pir.cfgs.items()},
        }
        print(json.dumps(summary, indent=2, ensure_ascii=False))
        return 0

    ins = [int(x) for x in args.inputs.split(",")] if args.inputs else None
    print(report(pir, tac=args.tac, sign=args.sign, reaching=args.reaching,
                 available=args.available, live=args.live, busy=args.busy,
                 interval=args.interval, pointer=args.pointer, ssa=args.ssa,
                 symbolic=args.symbolic, concolic=args.concolic, sbfl=args.sbfl,
                 slice_from=args.slice, inputs=ins, all_=args.all))
    return 0


def run_demo_suite() -> int:
    demos = Path(__file__).resolve().parents[2] / "demos"
    print("=" * 72)
    print("Provenance demo suite")
    print("=" * 72)
        # demo-suite runs every bundled example as a quick regression check
    for path in sorted(demos.glob("*.pal")):
        print(f"\n########## {path.name} ##########")
        pir = ProgramIR(parse(path.read_text(encoding="utf-8")))
        print(report(pir, all_=True, inputs=list(range(-6, 15))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
