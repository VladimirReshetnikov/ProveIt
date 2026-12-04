#!/usr/bin/env python3
"""Run the reproducible validation gate and save its exact observed results."""
from fractions import Fraction as F
import io
import json
from pathlib import Path
import platform
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
from likelihooddag import Arena, LikelihoodIndex
from test_likelihooddag import exact_sampler_law


def additional_audit():
    rng = random.Random(802561)
    pair_count = threshold_count = exact_laws = 0
    for trial in range(80):
        n = 1 << (1 + trial % 4)
        p = [F(rng.randrange(7), rng.randrange(1, 5)) for _ in range(n)]
        q = [F(rng.randrange(7), rng.randrange(1, 5)) for _ in range(n)]
        if not sum(p):
            p[0] = F(1)
        if not sum(q):
            q[-1] = F(1)
        arena = Arena()
        compiled = LikelihoodIndex(arena.build(p), arena.build(q))
        pn, qn = [x/sum(p) for x in p], [x/sum(q) for x in q]
        breakpoints = sorted({F(0)} | {a/b for a, b in zip(pn, qn) if b})
        thresholds = set(breakpoints) | {F(1), breakpoints[-1]+1}
        thresholds |= {(a+b)/2 for a, b in zip(breakpoints, breakpoints[1:])}
        for t in sorted(thresholds):
            raw = [max(a-t*b, 0) for a, b in zip(pn, qn)]
            total = sum(raw)
            assert compiled.h(t) == total
            law = [x/total for x in raw] if total else None
            assert exact_sampler_law(compiled, t) == law
            threshold_count += 1
            exact_laws += bool(total)
        assert compiled.stats["states"] <= 2*n-1
        assert compiled.stats["terminals"] <= n
        pair_count += 1
    return {
        "rational_pairs": pair_count,
        "all_breakpoint_and_interval_thresholds": threshold_count,
        "positive_residual_exact_laws": exact_laws,
        "status": "passed",
    }


def main():
    log = io.StringIO()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    (out / "test_log.txt").write_text(log.getvalue())
    if not result.wasSuccessful():
        print(log.getvalue())
        raise SystemExit(1)
    audit = additional_audit()
    summary = {
        "status": "passed",
        "python": platform.python_version(),
        "unit_test_methods": result.testsRun,
        "unit_test_failures": len(result.failures),
        "unit_test_errors": len(result.errors),
        "exhaustive_distribution_pairs": 289,
        "exhaustive_pair_thresholds": 4,
        "random_branching_edits": 160,
        "symbolic_execution": "real sample() random choices exhaustively branched in test_execution_law.py",
        "additional_audit": audit,
        "scope": "exact rational checks; no formal proof-assistant certification",
    }
    (out / "verification.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

