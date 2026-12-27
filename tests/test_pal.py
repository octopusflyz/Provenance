"""Comprehensive unittest suite for the Provenance analysis workbench."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from pal.syntax import parse, ParseError
from pal.ir import ProgramIR
from pal.dataflow import (SignAnalysis, ReachingDefinitions, AvailableExpressions,
                          LiveVariables, VeryBusyExpressions, Interval, IntervalAnalysis)
from pal.pointer import AndersenSolver, Constraint, ADDR, COPY, LOAD, STORE, InterproceduralPointerAnalysis
from pal.ssa import build_ssa, pretty as ssa_pretty
from pal.symbolic import SymbolicExecutor, ConcolicTester
from pal.fault_localizer import build_pdg, build_spectra, ddmin, Spectra


DEMOS = Path(__file__).resolve().parents[1] / "demos"


class FrontendTests(unittest.TestCase):
    def test_parse_error_span(self):
        with self.assertRaises(ParseError) as ctx:
            parse("fn main() { let x = ; }")
        self.assertIn("line 1", str(ctx.exception))

    def test_tac_single_operator(self):
        pir = ProgramIR(parse("fn main() { let x = 1 + 2 * 3; }"))
        for ins in pir.tac["main"]:
            self.assertTrue(ins.op)
            self.assertLessEqual(sum(v is not None for v in (ins.arg1, ins.arg2)), 2)

    def test_cfg_edges_labeled(self):
        pir = ProgramIR(parse("fn main() { let x = input(a); if (x > 0) { x = 1; } else { x = 2; } }"))
        cfg = pir.cfgs["main"]
        labels = {lbl for blk in cfg.blocks.values() for _, lbl in blk.succs}
        self.assertIn("true", labels)
        self.assertIn("false", labels)
        # Each block's dominators include itself and the entry.
        for b, dom in cfg.dominators.items():
            self.assertIn(b, dom)
            self.assertIn(cfg.entry, dom)

    def test_dominance_frontier_loop(self):
        pir = ProgramIR(parse("fn main() { let i = 0; while (i < 5) { i = i + 1; } }"))
        cfg = pir.cfgs["main"]
        self.assertTrue(any(cfg.df.values()), "loop header should appear in some DF")


class DataflowTests(unittest.TestCase):
    def test_five_classic_analyses_terminate(self):
        src = "fn main(){let a=input(x); let b=a+1; while(b>0){b=b-1;} print(b);}"
        cfg = ProgramIR(parse(src)).cfgs["main"]
        for cls in (SignAnalysis, ReachingDefinitions, AvailableExpressions,
                    LiveVariables, VeryBusyExpressions):
            res = cls(cfg).run()
            self.assertGreater(res.iterations, 0)
            self.assertEqual(set(res.IN), set(cfg.blocks))
            self.assertEqual(set(res.OUT), set(cfg.blocks))

    def test_interval_widening_narrowing_proves_loop(self):
        src = "fn main(){let i=0; while(i<10){i=i+1;} assert(i==10, ok);}"
        cfg = ProgramIR(parse(src)).cfgs["main"]
        res = IntervalAnalysis(cfg).run()
                # A loop must trigger widening to guarantee termination
        self.assertGreater(res.widenings, 0, "loop should trigger widening")
        checks = res.assert_checks(cfg)
        self.assertEqual(checks[0]["verdict"], "proven")

    def test_interval_detects_definite_failure(self):
        src = "fn main(){let x=1; assert(x==2, bad);}"
        cfg = ProgramIR(parse(src)).cfgs["main"]
        checks = IntervalAnalysis(cfg).run().assert_checks(cfg)
        self.assertEqual(checks[0]["verdict"], "definitely fails")

    def test_interval_widen_narrow_math(self):
        a = Interval(0, 1)
        b = Interval(0, 3)
        widened = a.widen(b)     # upper bound grows -> +inf, lower stable
        self.assertEqual(widened, Interval(0, float("inf")))
        narrowed = widened.narrow(Interval(0, 5))
        self.assertEqual(narrowed, Interval(0, 5))
        self.assertEqual(Interval(2, 3).mul(Interval(-1, 4)), Interval(-3, 12))


class PointerTests(unittest.TestCase):
    def test_andersen_four_constraints(self):
        cs = [Constraint(ADDR, "a", "x"), Constraint(COPY, "b", "a"),
              Constraint(STORE, "b", "y", "f"), Constraint(LOAD, "z", "b", "f"),
              Constraint(ADDR, "c", "c"), Constraint(COPY, "y", "c")]
        res = AndersenSolver(cs).solve()
        self.assertEqual(res.of("a"), {"obj(x)"})
        self.assertEqual(res.of("b"), {"obj(x)"})
        self.assertIn("obj(c)", res.of("z"))
        self.assertTrue(res.aliases("a", "b"))

    def test_context_sensitivity_prevents_bleeding(self):
        pir = ProgramIR(parse(DEMOS.joinpath("03_context_sensitivity.pal").read_text()))
        ci = InterproceduralPointerAnalysis(pir, k=0).solve()
        cs = InterproceduralPointerAnalysis(pir, k=1).solve()
        # Context-insensitive: p and q may alias (false positive).
                # k=0 merges call contexts and yields a false alias (expected)
        self.assertTrue(ci.aliases("set_first:p", "set_first:q"))
        # 1-callsite context-sensitive: no single call site makes p and q alias.
        for ctx in ("set_first<main@15>", "set_first<main@16>"):
            self.assertFalse(cs.aliases(f"{ctx}:p", f"{ctx}:q"))


class SSATests(unittest.TestCase):
    def test_phi_placement_on_loop(self):
        src = "fn main(){let i=0; while(i<10){i=i+1;} assert(i==10, ok);}"
        cfg = ProgramIR(parse(src)).cfgs["main"]
        res = build_ssa(cfg)
        text = ssa_pretty(res)
        self.assertIn("φ(", text)
        # Every use of a renamed variable must refer to a single static name.
        self.assertTrue(all(ins.result is None or "_" in ins.result
                            for ins in cfg.instrs if ins.op not in ("param",)))


class SymbolicTests(unittest.TestCase):
    def test_symbolic_finds_counterexample(self):
        pir = ProgramIR(parse(DEMOS.joinpath("02_buggy_guard.pal").read_text()))
        res = SymbolicExecutor(pir, max_paths=50, max_steps=300).run()
        self.assertTrue(res.bugs)
        self.assertTrue(any("lower_guard_bug" in str(b) for b in res.bugs))

    def test_symbolic_proves_clamp(self):
        pir = ProgramIR(parse(DEMOS.joinpath("04_interprocedural_clamp.pal").read_text()))
        res = SymbolicExecutor(pir, max_paths=100, max_steps=400).run()
        self.assertEqual(res.bugs, [])
        self.assertTrue(res.complete)

    def test_concolic_finds_branch_bug(self):
        pir = ProgramIR(parse(DEMOS.joinpath("02_buggy_guard.pal").read_text()))
        res = ConcolicTester(pir, max_iterations=25).run()
        self.assertTrue(res.bugs)


class FaultLocalizationTests(unittest.TestCase):
    def test_pdg_and_backward_slice(self):
        pir = ProgramIR(parse(DEMOS.joinpath("02_buggy_guard.pal").read_text()))
        cfg = pir.cfgs["main"]
        g = build_pdg(cfg)
        self.assertTrue(g.data_edges)
        self.assertTrue(g.ctrl_edges)
        assert_ins = next(i for i in cfg.instrs if i.op == "assert")
        sl = g.backward_slice(("main", cfg.idx(assert_ins)))
        self.assertIn(("main", cfg.idx(assert_ins)), sl)
        self.assertLess(len(sl), len(g.nodes) + 1)

    def test_sbfl_formulas(self):
        self.assertAlmostEqual(Spectra.ochiai(4, 0, 2, 4), 4 / (4 * 6) ** 0.5)
        self.assertAlmostEqual(Spectra.tarantula(4, 0, 2, 4), 0.75, places=5)
        pir = ProgramIR(parse(DEMOS.joinpath("02_buggy_guard.pal").read_text()))
        inputs = [{"seed#0": v} for v in range(-5, 15)]
        sp = build_spectra(pir, inputs)
        ranked = sp.rank("ochiai")
        self.assertEqual(len(ranked), len(sp.statements))
        self.assertGreaterEqual(ranked[0]["score"], ranked[-1]["score"])

    def test_ddmin_minimal(self):
        data = [1, 2, 3, 4, 5, 6, 7, 8]
        m = ddmin(data, lambda xs: sum(xs) >= 10)
        self.assertGreaterEqual(sum(m), 10)
                # 1-minimal: removing any single element eliminates the failure
        for i in range(len(m)):
            self.assertLess(sum(m[:i] + m[i + 1:]), 10)


if __name__ == "__main__":
    unittest.main(verbosity=2)
