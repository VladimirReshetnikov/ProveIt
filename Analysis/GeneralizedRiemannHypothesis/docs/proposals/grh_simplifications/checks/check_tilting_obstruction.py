#!/usr/bin/env python3
"""Exact counterexample to a target-rank-only all-precision slope bound."""
import json


def vlength(cardinality):
    value = 0
    while cardinality > 1 and cardinality % 3 == 0:
        cardinality //= 3
        value += 1
    assert cardinality == 1
    return value


def main():
    rows = []
    for k in (1, 2, 3):
        Ck = [(x, y) for x in range(3) for y in range(27)
              if (3**k * x) % 3 == 0 and (3**k * y) % 27 == 0]
        A = lambda x, y: (9*x + 3*y) % 27
        B = lambda x, y: (3*y) % 27
        assert {B(*z) for z in Ck} <= {A(*z) for z in Ck}
        baseline = vlength(sum(A(*z) == 0 for z in Ck))
        kernels = [vlength(sum((u*A(*z)-B(*z)) % 27 == 0 for z in Ck))
                   for u in range(3)]
        rows.append({"precision": k, "baseline_kernel_length": baseline,
                     "slope_kernel_lengths": kernels,
                     "bad_residue_slopes": [u for u in range(3)
                                            if kernels[u] > baseline]})
    assert [(r["baseline_kernel_length"], r["slope_kernel_lengths"]) for r in rows] == [
        (1, [2, 1, 1]), (2, [2, 2, 2]), (2, [2, 3, 2])]
    bad = sorted({u for r in rows for u in r["bad_residue_slopes"]})
    assert bad == [0, 1]
    print(json.dumps({"all_assertions_passed": True,
                      "target_rank": 1, "all_precision_bad_slopes": bad,
                      "rows": rows}, indent=2))


if __name__ == "__main__":
    main()
