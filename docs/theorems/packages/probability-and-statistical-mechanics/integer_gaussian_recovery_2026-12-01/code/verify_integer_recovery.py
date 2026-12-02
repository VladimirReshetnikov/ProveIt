#!/usr/bin/env python3
"""Reproduce exact finite examples and optional Gaussian diagnostics.

Exact checks are independent checks of examples, not a formal verification of
the universal mathematical theorems. Optional Monte Carlo is illustrative.

Usage: python3 code/verify_integer_recovery.py [--skip-monte-carlo]
Outputs are written beneath the package's verification/ directory.
"""

from __future__ import annotations

import argparse
import csv
from fractions import Fraction as F
import json
from math import sqrt
from pathlib import Path

from exact_integer_basis import canonical_basis, congruence, exact_minimizers, score


def boundary_matrix(t):
    # kappa=4 and t=alpha/sqrt(17). Sharp alpha is 1/sqrt(17),
    # so the exact rational boundary is t=1/17.
    return [[1 - t, -8 * t], [-8 * t, 4 * (1 + t)]]


def canonical_winners(result):
    return {canonical_basis(basis) for basis in result["minimizers"]}


def exact_checks():
    identity = canonical_basis([[1, 0], [0, 1]])
    shear = canonical_basis([[1, 0], [1, 1]])
    results = []
    for label, t in [("below", F(1, 18)), ("at", F(1, 17)), ("above", F(1, 16))]:
        s = boundary_matrix(t)
        result = exact_minimizers(s)
        result.update({"case": f"sharp_boundary_{label}", "t": str(t)})
        difference = score(s, [[1, 0], [1, 1]]) - score(s, [[1, 0], [0, 1]])
        expected = (1 - t) * (1 - 17 * t)
        assert difference == expected
        result["shear_minus_identity_score"] = str(difference)
        result["exact_formula_check"] = True
        winners = canonical_winners(result)
        if label == "below":
            assert winners == {identity}
        elif label == "at":
            assert identity in winners and shear in winners
        else:
            assert identity not in winners and F(result["minimum_score"]) < F(result["identity_score"])
        results.append(result)

    # The mixing matrix is nontrivial, with all statements checked after
    # congruence. The correct inverse is [[1,0],[-1,1]].
    a = [[1, 0], [1, 1]]
    ainv = [[1, 0], [-1, 1]]
    source_covariance = boundary_matrix(F(1, 18))
    observed_covariance = congruence(a, source_covariance)
    mixed = exact_minimizers(observed_covariance)
    mixed["case"] = "nontrivial_unimodular_mixing"
    mixed["mixing_matrix"] = a
    mixed["expected_inverse"] = ainv
    assert canonical_winners(mixed) == {canonical_basis(ainv)}
    assert score(observed_covariance, ainv) == score(source_covariance, [[1, 0], [0, 1]])
    results.append(mixed)

    # The zero-noise graded gap is exact simultaneously for arbitrary star
    # support sizes, and these checks use rational arithmetic only.
    star_checks = []
    for n in range(2, 9):
        d = [[F(1 if i == 0 else 4) if i == j else F(0) for j in range(n)] for i in range(n)]
        baseline = F(4) ** (n - 1)
        for k in range(n):
            u = [[int(i == j) for j in range(n)] for i in range(n)]
            for i in range(1, k + 1):
                u[i][0] = 1
            ratio = score(d, u) / baseline
            assert ratio == F(5, 4) ** k
            star_checks.append({"n": n, "changed_rows": k, "score_ratio": str(ratio)})
    return {"exact_cases": results, "graded_gap_star_cases": star_checks, "all_exact_assertions_passed": True}


def wilson_interval(successes, total, z=2.5758293035489004):
    p = successes / total
    denom = 1 + z * z / total
    center = (p + z * z / (2 * total)) / denom
    half = z * sqrt(p * (1 - p) / total + z * z / (4 * total * total)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def monte_carlo(path):
    try:
        import numpy as np
    except ImportError:
        return {"status": "skipped", "reason": "Optional NumPy dependency unavailable"}
    rng = np.random.default_rng(20261201)
    trials = 30_000
    rows = []
    for kappa in [1, 4, 16]:
        for samples in [8, 16, 32, 64, 128]:
            errors = 0
            for start in range(0, trials, 500):
                batch = min(500, trials - start)
                x = rng.standard_normal((batch, samples))
                y = rng.standard_normal((batch, samples)) * sqrt(kappa)
                # This is exactly score reversal for replacing high-variance
                # coordinate y by x+y while retaining x.
                errors += int(np.count_nonzero(np.sum(x * x + 2 * x * y, axis=1) <= 0))
            lo, hi = wilson_interval(errors, trials)
            rows.append({
                "kappa": kappa, "samples": samples, "trials": trials,
                "reversals": errors, "empirical_probability": errors / trials,
                "wilson_99_low": lo, "wilson_99_high": hi,
                "proved_chernoff_upper_bound": (1 + 1 / (4 * kappa)) ** (-samples / 2),
            })
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    return {"status": "completed", "seed": 20261201, "trials_per_case": trials,
            "cases": len(rows), "csv": path.name,
            "interpretation": "Illustrative Monte Carlo, not a proof or a coverage guarantee"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-monte-carlo", action="store_true")
    args = parser.parse_args()
    package = Path(__file__).resolve().parent.parent
    out = package / "verification"
    out.mkdir(exist_ok=True)
    report = exact_checks()
    report["proof_status"] = "Exact examples only; universal theorems have human-readable proofs in the paper"
    report["monte_carlo"] = {"status": "skipped by flag"} if args.skip_monte_carlo else monte_carlo(out / "row_reversal.csv")
    target = out / "verification.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"output": str(target), "exact_cases": len(report["exact_cases"]),
                      "star_cases": len(report["graded_gap_star_cases"]),
                      "all_exact_assertions_passed": report["all_exact_assertions_passed"],
                      "monte_carlo": report["monte_carlo"]}, indent=2))


if __name__ == "__main__":
    main()
