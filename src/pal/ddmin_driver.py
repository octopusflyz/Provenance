"""Delta-debugging driver for PAL assertions.

Given a PAL file and a concrete seed input, find a 1-minimal failing input
with Zeller's ddmin algorithm. The seed is interpreted as comma-separated
integer input values (one value per ``input(name)`` occurrence in execution
order), and the failure predicate is "some assertion fails during execution".

Usage:
    python3 -m pal.ddmin_driver demos/02_buggy_guard.pal --seed 5,5,5,5,5,5
"""

from __future__ import annotations

import argparse
from pathlib import Path

from .syntax import parse
from .ir import ProgramIR
from .symbolic import ConcolicTester
from .fault_localizer import ddmin


def run_with_vector(pir: ProgramIR, vector: list[int]) -> bool:
    """Return True iff executing with ``vector`` triggers an assertion failure."""
    tester = ConcolicTester(pir, max_steps=1000)
    # Map vector positions to the symbolic input keys produced by the TAC
    # lowering: ``<name>#<ordinal>``, in first-use order.
    keys: list[str] = []
    seen: dict[str, int] = {}
    for ins in pir.tac["main"]:
        if ins.op == "input":
            k = seen.get(ins.meta, 0)
            seen[ins.meta] = k + 1
            keys.append(f"{ins.meta}#{k}")
    inputs = {key: vector[i] for i, key in enumerate(keys) if i < len(vector)}
    bugs, _, _ = tester.concrete_run(inputs)
    return bool(bugs)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="ddmin failure-input minimizer for PAL")
    ap.add_argument("file", type=Path)
    ap.add_argument("--seed", required=True,
                    help="comma-separated seed input vector, e.g. 3,3,3,3")
    args = ap.parse_args(argv)
    vector = [int(x) for x in args.seed.split(",")]
    pir = ProgramIR(parse(args.file.read_text(encoding="utf-8")))
    test = lambda xs: run_with_vector(pir, xs)
    if not test(vector):
        print("seed input does not trigger any assertion failure")
        return 1
        # Explicitly verify 1-minimality of the ddmin result
    minimal = ddmin(vector, test)
    print(f"original input: {vector}")
    print(f"ddmin 1-minimal failing input: {minimal}")
    # Verify 1-minimality explicitly.
    for i in range(len(minimal)):
        shrunk = minimal[:i] + minimal[i + 1:]
        assert not test(shrunk), "ddmin result is not 1-minimal"
    print("1-minimality verified (removing any single element fixes the failure)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
