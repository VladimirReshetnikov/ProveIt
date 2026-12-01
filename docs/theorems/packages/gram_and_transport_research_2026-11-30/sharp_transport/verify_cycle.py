#!/usr/bin/env python3
"""Integer-only checks for the finite sign-cycle obstruction.

The all-m mathematical proof is in sharp_transport.tex. This checks m=2..16
and the explicit attaining construction. It does not validate the analytic
coupling input, the trigonometric formulas, or novelty claims.
"""
import argparse
from collections import Counter
from itertools import product
import json
from math import comb
from pathlib import Path


def check_cycle(m):
    histogram = Counter()
    for signs in product((-1, 1), repeat=m):
        extended = signs + (-signs[0],)
        flips = sum(extended[j] != extended[j + 1] for j in range(m))
        assert flips >= 1 and flips % 2 == 1
        histogram[flips] += 1
    expected = {k: 2 * comb(m, k) for k in range(1, m + 1, 2)}
    assert dict(histogram) == expected
    assert sum(histogram.values()) == 2 ** m

    positive_counts = [0] * m
    flip_counts = [0] * m
    for cut in range(m):
        for first in (-1, 1):
            signs = tuple(first if j <= cut else -first for j in range(m))
            extended = signs + (-first,)
            flips = [extended[j] != extended[j + 1] for j in range(m)]
            assert sum(flips) == 1 and flips[cut]
            for j in range(m):
                positive_counts[j] += signs[j] == 1
                flip_counts[j] += flips[j]
    assert positive_counts == [m] * m
    assert flip_counts == [2] * m
    return {
        "m": m,
        "all_sign_vectors_checked": 2 ** m,
        "flip_histogram": dict(sorted(histogram.items())),
        "minimum_flips": min(histogram),
        "attaining_construction_outcomes": 2 * m,
        "positive_sign_counts": positive_counts,
        "edge_flip_counts": flip_counts,
        "exact_edge_flip_probability": {"numerator": 1, "denominator": m},
        "passed": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=16)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("cycle_verification.json"))
    args = parser.parse_args()
    if not 2 <= args.max_m <= 22:
        parser.error("--max-m must be between 2 and 22")
    results = [check_cycle(m) for m in range(2, args.max_m + 1)]
    report = {
        "scope": "Integer-only finite sign-cycle and single-cut checks",
        "not_checked": ["analytic coupling input", "trigonometric estimates",
                        "infinite-dimensional existence", "novelty or priority"],
        "total_sign_vectors_checked": sum(r["all_sign_vectors_checked"] for r in results),
        "all_passed": all(r["passed"] for r in results),
        "results": results,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: {len(results)} cycle sizes, "
          f"{report['total_sign_vectors_checked']} sign vectors; "
          "all single-cut marginal and edge counts exact.")
    print(args.output)


if __name__ == "__main__":
    main()
