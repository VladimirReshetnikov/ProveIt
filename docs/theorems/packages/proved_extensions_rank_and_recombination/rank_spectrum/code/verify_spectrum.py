#!/usr/bin/env python3
"""Exact exhaustive checks for decomposable-cubic rank spectra.

For each 3 <= r <= 6 this enumerates every homogeneous quadratic Q.
The complete integer Walsh transform of Q+abc checks every linear
perturbation; changing the constant negates it. Thus all quadratic
perturbations, including their affine parts, are covered exactly.
NumPy is used only for integer arrays, never floating-point arithmetic.
"""
from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path

import numpy as np


def rank_gf2(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)


def nullspace_gf2(rows: list[int], n: int) -> list[int]:
    a = list(rows)
    pivots = []
    next_row = 0
    for col in range(n):
        found = next((i for i in range(next_row, len(a)) if a[i] >> col & 1), None)
        if found is None:
            continue
        a[next_row], a[found] = a[found], a[next_row]
        for i in range(len(a)):
            if i != next_row and a[i] >> col & 1:
                a[i] ^= a[next_row]
        pivots.append(col)
        next_row += 1
    basis = []
    for free in range(n):
        if free in pivots:
            continue
        v = 1 << free
        for i, p in enumerate(pivots):
            if a[i] >> free & 1:
                v |= 1 << p
        assert all((v & row).bit_count() % 2 == 0 for row in rows)
        basis.append(v)
    return basis


def invariants(r: int, pairs: list[tuple[int, int]], mask: int) -> tuple[int, int, int]:
    rows = [0] * r
    for bit, (i, j) in enumerate(pairs):
        if mask >> bit & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    ww = [rows[i] >> 3 for i in range(3, r)]
    rank = rank_gf2(ww)
    assert rank % 2 == 0
    s = rank // 2
    radical = nullspace_gf2(ww, r - 3)
    cross = []
    for z in radical:
        cross.append(sum((((rows[u] >> 3) & z).bit_count() % 2) << u for u in range(3)))
    k = rank_gf2(cross)
    t = r - 3 - 2 * s - k
    assert t >= 0 and 0 <= k <= 3
    return s, k, t


def predicted_census(r: int, s: int, k: int, t: int) -> Counter:
    m, mult = 2 ** (s + t), 4 ** s
    rows = {
        0: {2 * m: 7 * mult, 6 * m: mult},
        1: {4 * m: 8 * mult, 8 * m: 2 * mult},
        2: {8 * m: 16 * mult},
        3: {8 * m: 64 * mult},
    }
    ans = Counter(rows[k])
    zero = 2 ** r - sum(ans.values())
    if zero:
        ans[0] = zero
    return ans


def fwht_rows(a: np.ndarray) -> np.ndarray:
    out = np.array(a, dtype=np.int64, copy=True)
    width = 1
    while width < out.shape[1]:
        view = out.reshape(out.shape[0], -1, 2 * width)
        left, right = view[:, :, :width].copy(), view[:, :, width:].copy()
        view[:, :, :width] = left + right
        view[:, :, width:] = left - right
        width *= 2
    return out


def predicted_biases(r: int) -> set[int]:
    vals = {0}
    for e in range(r // 2, r + 1):
        vals.update((2 ** e, -(2 ** e)))
    for e in range(r // 2, r - 1):
        vals.update((3 * 2 ** e, -3 * 2 ** e))
    return vals


def exhaustive_dimension(r: int) -> dict:
    pairs = list(itertools.combinations(range(r), 2))
    masks = np.arange(2 ** len(pairs), dtype=np.int64)
    points = np.arange(2 ** r, dtype=np.int64)
    truth = np.zeros((len(masks), len(points)), dtype=np.int8)
    for bit, (i, j) in enumerate(pairs):
        truth ^= (((masks >> bit) & 1)[:, None] * (((points >> i) & 1) * ((points >> j) & 1))[None, :]).astype(np.int8)
    quad_walsh = fwht_rows(1 - 2 * truth)
    cubic = ((points & 7) == 7).astype(np.int8)
    walsh = fwht_rows(1 - 2 * (truth ^ cubic))
    types = Counter()
    for mask, row in enumerate(walsh):
        s, k, t = invariants(r, pairs, mask)
        got = Counter(np.abs(row).tolist())
        expect = predicted_census(r, s, k, t)
        assert got == expect, (r, mask, (s, k, t), got, expect)
        assert sum(int(v) ** 2 for v in row) == 4 ** r
        types[f"s={s},k={k},t={t}"] += 1
    values = set(int(v) for v in np.unique(walsh)) | set(int(v) for v in np.unique(quad_walsh))
    values |= {-v for v in values}
    assert values == predicted_biases(r), (r, sorted(values), sorted(predicted_biases(r)))
    ranks = sorted((2 ** r - v) // 2 for v in values)
    assert len(ranks) == 4 * ((r + 1) // 2) + 1
    return {
        "dimension": r,
        "homogeneous_quadratics_enumerated": len(masks),
        "full_quadratic_perturbations_covered": len(masks) * 2 ** (r + 1),
        "census_matches": True,
        "complete_bias_set_matches": True,
        "biases": sorted(values),
        "ranks": ranks,
        "invariant_types": dict(sorted(types.items())),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-r", type=int, default=6)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("verify_spectrum_results.json"))
    args = parser.parse_args()
    assert 3 <= args.max_r <= 6, "Exhaustive memory budget intentionally capped at six variables."
    results = [exhaustive_dimension(r) for r in range(3, args.max_r + 1)]
    report = {
        "status": "PASS",
        "arithmetic": "exact integer arrays and GF(2) elimination",
        "coverage": "All homogeneous quadratics Q; every affine part is covered by Walsh frequency shifts and global sign.",
        "results": results,
        "total_homogeneous_quadratics": sum(x["homogeneous_quadratics_enumerated"] for x in results),
        "total_full_quadratic_perturbations": sum(x["full_quadratic_perturbations_covered"] for x in results),
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "dimensions": [3, args.max_r], "total_homogeneous_quadratics": report["total_homogeneous_quadratics"], "total_full_quadratic_perturbations": report["total_full_quadratic_perturbations"], "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
