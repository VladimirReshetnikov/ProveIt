#!/usr/bin/env python3
"""Exact checks of the manuscript's matrix-product/convolution reduction.

The matrix-product oracle below is the elementary cubic algorithm. These
tests check the blocking identities, both sentinel layers, cyclic wraparound,
and value-only witness encoding. They do not implement or benchmark the
imported fast matrix-product theorem.
"""

from __future__ import annotations

import argparse
import json
from math import isqrt
from pathlib import Path
from random import Random
from typing import Optional, Sequence


def minplus_product_naive(X: Sequence[Sequence[int]], Y: Sequence[Sequence[int]]) -> list[list[int]]:
    """Exact cubic min-plus matrix multiplication used only as an oracle."""

    q = len(X)
    assert q > 0 and len(Y) == q
    assert all(len(row) == q for row in X) and all(len(row) == q for row in Y)
    return [[min(int(X[t][u]) + int(Y[u][v]) for u in range(q))
             for v in range(q)] for t in range(q)]


def blocked_linear_convolution(
    a: Sequence[int], b: Sequence[int], *, omit_last_block: bool = False
) -> tuple[list[int], dict]:
    """The explicit q+1-product construction from the manuscript.

    X[t,u] = a[t*q+u]
    Y_d[u,v] = b[d*q+v-u]
    (X star Y_d)[t,v] contributes to k=(t+d)*q+v.

    Every invalid array access uses a finite sentinel greater than three
    times the maximum absolute original entry. `omit_last_block` is solely
    for the regression test proving that d=q cannot be dropped.
    """

    s = len(a)
    assert s == len(b) and s >= 1
    q = isqrt(s)
    q += int(q * q < s)
    maximum = max([1] + [abs(int(x)) for x in a] + [abs(int(x)) for x in b])
    sentinel = 3 * maximum + 1
    assert sentinel > 3 * maximum
    X = [[int(a[t * q + u]) if t * q + u < s else sentinel
          for u in range(q)] for t in range(q)]
    output: list[Optional[int]] = [None] * (2 * s - 1)
    product_count = q if omit_last_block else q + 1
    for d in range(product_count):
        Y = [[int(b[d * q + v - u]) if 0 <= d * q + v - u < s else sentinel
              for v in range(q)] for u in range(q)]
        Z = minplus_product_naive(X, Y)
        for t in range(q):
            for v in range(q):
                k = (t + d) * q + v
                if 0 <= k < len(output):
                    if output[k] is None or Z[t][v] < output[k]:
                        output[k] = Z[t][v]
    # Even the deliberately incomplete construction has numerical candidates
    # at all positions used in its regression example, possibly padding-only.
    final = [2 * sentinel if value is None else int(value) for value in output]
    return final, {"length": s, "q": q, "products": product_count,
                   "maximum_absolute_entry": maximum, "padding_sentinel": sentinel}


def direct_minplus(
    a: Sequence[Optional[int]], b: Sequence[Optional[int]], *, cyclic: bool
) -> list[Optional[tuple[int, int, int]]]:
    """Independent pair enumeration with the same deterministic left tie rule."""

    s = len(a)
    assert s == len(b)
    output: list[Optional[tuple[int, int, int]]] = [None] * (s if cyclic else 2 * s - 1)
    for i, left in enumerate(a):
        if left is None:
            continue
        for j, right in enumerate(b):
            if right is None:
                continue
            k = (i + j) % s if cyclic else i + j
            candidate = (int(left) + int(right), i, j)
            if output[k] is None or candidate < output[k]:
                output[k] = candidate
    return output


def encoded_blocked_convolution(
    a: Sequence[Optional[int]], b: Sequence[Optional[int]], *, cyclic: bool
) -> tuple[list[Optional[tuple[int, int, int]]], dict]:
    """Replace holes by H, encode one witness index, then use the blocking."""

    s = len(a)
    assert s >= 1 and s == len(b)
    W = max([0] + [abs(int(x)) for x in list(a) + list(b) if x is not None])
    H = 4 * W + 1
    K = s + 1
    assert H - W > 2 * W
    left = [K * (H if x is None else int(x)) + i for i, x in enumerate(a)]
    right = [K * (H if x is None else int(x)) for x in b]
    ordinary, metadata = blocked_linear_convolution(left, right)
    if cyclic:
        encoded = [min(ordinary[k], ordinary[k + s]) if k + s < len(ordinary)
                   else ordinary[k] for k in range(s)]
    else:
        encoded = ordinary
    decoded = []
    negative_decodings = 0
    for k, value in enumerate(encoded):
        optimum, i = divmod(value, K)  # Euclidean floor division, including negatives.
        if optimum > 2 * W:
            decoded.append(None)
            continue
        assert 0 <= i < s
        j = (k - i) % s if cyclic else k - i
        assert 0 <= j < s
        assert a[i] is not None and b[j] is not None
        assert int(a[i]) + int(b[j]) == optimum
        assert ((i + j) % s == k) if cyclic else (i + j == k)
        negative_decodings += int(optimum < 0)
        decoded.append((optimum, i, j))
    return decoded, {**metadata, "unencoded_cost_bound": W,
                     "unused_entry_sentinel": H, "witness_radix": K,
                     "negative_witness_decodings": negative_decodings}


def verify_pair_coverage(s: int) -> dict:
    """Every original pair has exactly the indexed representation used in proof."""

    q = isqrt(s) + int(isqrt(s) ** 2 < s)
    uses_last_block = 0
    for i in range(s):
        t, u = divmod(i, q)
        for j in range(s):
            d, v = divmod(j + u, q)
            assert 0 <= t < q and 0 <= u < q
            assert 0 <= d <= q and 0 <= v < q
            assert j == d * q + v - u
            assert i + j == (t + d) * q + v
            uses_last_block += int(d == q)
    return {"length": s, "q": q, "checked_pairs": s * s,
            "pairs_using_d_equal_q": uses_last_block}


def run_checks() -> dict:
    rng = Random(20261201)
    lengths = list(range(1, 41)) + [48, 49, 50, 63, 64, 65, 80, 99, 100, 101]
    coverage = [verify_pair_coverage(s) for s in lengths]
    full_cases = 0
    sparse_cases = 0
    negative_decodings = 0
    unreachable_outputs = 0
    maximum_checked_sentinel = 0
    for s in lengths:
        for _ in range(4):
            a = [rng.randrange(-100, 101) for _ in range(s)]
            b = [rng.randrange(-100, 101) for _ in range(s)]
            blocked, meta = blocked_linear_convolution(a, b)
            direct = direct_minplus(a, b, cyclic=False)
            assert blocked == [entry[0] for entry in direct if entry is not None]
            assert meta["products"] == meta["q"] + 1
            cyclic = [min(blocked[k], blocked[k + s]) if k + s < len(blocked)
                      else blocked[k] for k in range(s)]
            assert cyclic == [entry[0] for entry in direct_minplus(a, b, cyclic=True)
                              if entry is not None]
            full_cases += 1

            sparse_a = [None if rng.randrange(4) == 0 else x for x in a]
            sparse_b = [None if rng.randrange(4) == 0 else x for x in b]
            # Some complete-empty operands exercise H-only unreachable outputs.
            if s % 11 == 0:
                sparse_a = [None] * s
            for cyclic_flag in (False, True):
                decoded, encoded_meta = encoded_blocked_convolution(
                    sparse_a, sparse_b, cyclic=cyclic_flag)
                assert decoded == direct_minplus(sparse_a, sparse_b, cyclic=cyclic_flag)
                assert encoded_meta["padding_sentinel"] > 3 * encoded_meta["maximum_absolute_entry"]
                negative_decodings += encoded_meta["negative_witness_decodings"]
                unreachable_outputs += sum(entry is None for entry in decoded)
                maximum_checked_sentinel = max(maximum_checked_sentinel, encoded_meta["padding_sentinel"])
                sparse_cases += 1

    # Ensure the last d=q block is indispensable, not merely redundant padding.
    a = [100] * 9
    b = [100] * 9
    a[2] = b[8] = -100
    complete, complete_meta = blocked_linear_convolution(a, b)
    incomplete, _ = blocked_linear_convolution(a, b, omit_last_block=True)
    assert complete[10] == -200 and incomplete[10] != -200

    # Explicitly check floor division on a negative optimum and all-zero W.
    special_cases = [
        ([-7, None, 2, -3], [0, -5, None, 1]),
        ([None], [None]),
        ([0, None, 0], [None, 0, 0]),
        ([10 ** 80, -(10 ** 80), None], [-(10 ** 80), None, 10 ** 80]),
    ]
    for a, b in special_cases:
        for cyclic in (False, True):
            obtained, _ = encoded_blocked_convolution(a, b, cyclic=cyclic)
            assert obtained == direct_minplus(a, b, cyclic=cyclic)
    assert negative_decodings > 0 and unreachable_outputs > 0
    assert any(case["pairs_using_d_equal_q"] > 0 for case in coverage)
    return {
        "all_passed": True,
        "seed": 20261201,
        "scope": "exact blocking, cyclic folding, finite sentinels and witness identities only",
        "oracle": "naive exact cubic min-plus matrix multiplication",
        "fast_algorithm_implemented": False,
        "lengths": lengths,
        "full_signed_array_cases": full_cases,
        "sparse_encoded_cases_linear_and_cyclic": sparse_cases,
        "additional_edge_cases_linear_and_cyclic": 2 * len(special_cases),
        "negative_witness_decodings": negative_decodings,
        "unreachable_outputs_checked": unreachable_outputs,
        "largest_padding_sentinel_in_random_checks": maximum_checked_sentinel,
        "last_block_regression": {"length": 9, "index": 10, "correct_value": complete[10],
                                  "value_if_d_equal_q_omitted": incomplete[10],
                                  "required_products": complete_meta["products"]},
        "pair_coverage": coverage,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent.parent / "validation" / "dense_reduction_results.json")
    args = parser.parse_args()
    results = run_checks()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_passed": results["all_passed"],
                      "full_signed_cases": results["full_signed_array_cases"],
                      "sparse_encoded_cases": results["sparse_encoded_cases_linear_and_cyclic"],
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
