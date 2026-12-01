#!/usr/bin/env python3
"""Exact finite checks for the Boolean-cube variance asymptotics.

Uses only the Python standard library.  Run from any directory:

    python3 verify_barycentric.py --output ../verification/barycentric_results.json

The checks cover the finite moment identities, the atomic dual formulas,
small permutation symmetrizations, and every forbidden Walsh coefficient
of two explicitly enumerated small lifted cells.  They do not verify the
external Kuperberg--Lovett--Peled existence theorem, or constitute a formal
verification of the asymptotic theorem.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
import json
from math import comb, gcd, lcm, prod
from pathlib import Path


def parity_sign(n: int) -> int:
    # Unlike (-1)**n, this remains exact for negative n.
    return -1 if n % 2 else 1


def integer_barycentric_weights(nodes: list[int]) -> list[int]:
    assert nodes == sorted(set(nodes))
    denoms = [prod(abs(x - y) for y in nodes if y != x) for x in nodes]
    common = lcm(*denoms)
    weights = [common // d for d in denoms]
    divisor = gcd(*weights)
    return [w // divisor for w in weights]


def moments_and_variance(nodes: list[int], weights: list[int], k: int) -> F:
    assert len(nodes) == k + 1
    for j in range(k):
        assert sum(parity_sign(x) * w * x**j for x, w in zip(nodes, weights)) == 0
    total = sum(weights)
    mean = F(sum(x * w for x, w in zip(nodes, weights)), total)
    second = F(sum(x * x * w for x, w in zip(nodes, weights)), total)
    return second - mean * mean


def dual_weights(nodes: list[F]) -> list[F]:
    m = len(nodes)
    assert nodes == sorted(set(nodes)) and all(nodes)
    product = prod(nodes)
    weights = [
        parity_sign(m - 1) * product
        / (x * x * prod(x - y for j, y in enumerate(nodes) if j != i))
        for i, x in enumerate(nodes)
    ]
    for j in range(1, m + 1):
        assert sum(w * x**j for x, w in zip(nodes, weights)) == (1 if j == 1 else 0)
    assert all(weights[i] * weights[i + 1] < 0 for i in range(m - 1))
    return weights


def lattice_nodes(remote: list[F], n: int) -> list[int]:
    """Round the remote sites, preserving alternating parities exactly."""
    negatives = sum(x < 0 for x in remote)
    nodes = [0, 1, 2, 3]
    for i, t in enumerate(remote, 1):
        required_parity = (i + negatives - 1) % 2
        r = round(F(3, 2) + n * t)
        if r % 2 != required_parity:
            r += 1
        nodes.append(r)
    nodes.sort()
    assert len(nodes) == len(set(nodes))
    assert all((b - a) % 2 for a, b in zip(nodes, nodes[1:]))
    first = nodes[0]
    return [x - first for x in nodes]


def asymptotic_checks() -> list[dict]:
    # k=6 uses rational approximations of the optimal three-node geometry.
    # Cases k>=8 below are convenient test configurations, not claimed optima.
    a = F(264686788010392, 10**15)
    b = F(363742894941504, 10**15)
    configs = {
        4: [F(1)],
        5: [-F(1, 2), F(1, 2)],
        6: [-a, b, 1 - a],
        7: [-F(1, 2), -F(1, 4), F(1, 4), F(1, 2)],
        8: [-F(1, 2), -F(1, 4), F(1, 8), F(1, 4), F(1, 2)],
        9: [-F(1, 2), -F(1, 3), -F(1, 6), F(1, 6), F(1, 3), F(1, 2)],
        10: [-F(1, 2), -F(3, 8), -F(1, 4), F(1, 8), F(1, 4), F(3, 8), F(1, 2)],
    }
    out = []
    for k, remote in configs.items():
        assert max([F(0), *remote]) - min([F(0), *remote]) <= 1
        v = dual_weights(remote)
        coefficient = 3 * sum(abs(x) for x in v)
        data = []
        for n in (100, 1000, 10000):
            nodes = lattice_nodes(remote, n)
            weights = integer_barycentric_weights(nodes)
            variance = moments_and_variance(nodes, weights, k)
            correction = n * (4 * variance - 3)
            data.append({
                "scale_n": n,
                "span": nodes[-1] - nodes[0],
                "nodes": nodes,
                "positive_integer_weights": weights,
                "all_k_alternating_moments_zero": True,
                "sign_sum_variance_exact": str(4 * variance),
                "n_times_variance_minus_3": float(correction),
                "difference_from_asymptotic_coefficient": float(correction - coefficient),
            })
        out.append({
            "k": k,
            "remote_nodes_exact": list(map(str, remote)),
            "dual_weights_exact": list(map(str, v)),
            "configuration_coefficient_exact": str(coefficient),
            "configuration_coefficient_decimal": float(coefficient),
            "coefficient_scope": "configuration-specific; not a general optimality certificate",
            "finite_laws": data,
        })
    return out


def low_masks(d: int, k: int):
    for size in range(k):
        for positions in combinations(range(d), size):
            yield sum(1 << p for p in positions)


def check_permutation_multiset(d: int, k: int, nodes: list[int]) -> dict:
    """Use the full S_d, only in small dimensions, to check the orbit step."""
    weights = integer_barycentric_weights(nodes)
    moments_and_variance(nodes, weights, k)
    orbit_counts = {r: Counter() for r in nodes}
    permutation_count = 0
    for permutation in permutations(range(d)):
        permutation_count += 1
        for r in nodes:
            image = sum(1 << permutation[j] for j in range(r))
            orbit_counts[r][image] += 1
    masks = list(low_masks(d, k))
    for r in nodes:
        for mask in masks:
            size = mask.bit_count()
            numerator = sum(m for x, m in orbit_counts[r].items() if x & mask == mask)
            expected = F(comb(r, size), comb(d, size)) if size <= r else F(0)
            assert F(numerator, permutation_count) == expected
    multiplicities: Counter = Counter()
    for r, weight in zip(nodes, weights):
        for x, count in orbit_counts[r].items():
            multiplicities[x] += weight * count
    for mask in masks:
        assert sum(
            parity_sign(x.bit_count()) * count
            for x, count in multiplicities.items()
            if x & mask == mask
        ) == 0
    assert max(multiplicities.values()) <= permutation_count * max(weights)
    return {
        "base_dimension": d,
        "k": k,
        "weight_nodes": nodes,
        "permutation_family": "full symmetric group (small-dimension check only)",
        "permutations_enumerated": permutation_count,
        "monomial_masks_checked": len(masks),
        "orbit_averages_exact": True,
        "signed_low_degree_moments_exact": True,
        "multiplicity_bound_verified": True,
    }


def check_small_lift(k: int) -> dict:
    """Enumerate a whole cell from M_x=1+x_0, which varies within layers."""
    d = k + 1
    multiplicity = {x: 1 + (x & 1) for x in range(1 << d)}
    # Weighted indicator M_x has degree 1=d-k, hence the base moments vanish.
    for mask in low_masks(d, k):
        assert sum(
            parity_sign(x.bit_count()) * count
            for x, count in multiplicity.items()
            if x & mask == mask
        ) == 0
    ell = 1
    s = k * ell
    dimension = d + 2 * s
    raw_mask = (1 << s) - 1
    cell = []
    for x, count in multiplicity.items():
        for z in range(1 << s):
            label = z.bit_count() % 2
            if label < count:
                cell.append(x | (z << d) | ((raw_mask ^ z) << (d + s)))
    assert len(cell) == len(set(cell))
    assert len(cell) == (1 << (s - ell)) * sum(multiplicity.values())
    histogram = Counter(word.bit_count() for word in cell)
    expected = Counter()
    for x, count in multiplicity.items():
        expected[x.bit_count() + s] += (1 << (s - ell)) * count
    assert histogram == expected
    full_mask = (1 << dimension) - 1
    checked = 0
    for low_mask in low_masks(dimension, k):
        forbidden_mask = full_mask ^ low_mask
        coefficient_numerator = sum(
            parity_sign((word & forbidden_mask).bit_count()) for word in cell
        )
        assert coefficient_numerator == 0
        checked += 1
    assert checked == sum(comb(dimension, j) for j in range(k))
    return {
        "k": k,
        "base_dimension": d,
        "base_multiplicity": "M_x = 1 + x_0 (not constant on weight layers)",
        "auxiliary_label_bits": ell,
        "ambient_dimension": dimension,
        "cell_cardinality": len(cell),
        "whole_cell_enumerated": True,
        "forbidden_walsh_coefficients_checked": checked,
        "all_forbidden_coefficients_zero": True,
        "degree_at_most": dimension - k,
        "weight_enumerator_identity_exact": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Optional JSON results path")
    args = parser.parse_args()
    results = {
        "arithmetic": "exact integers and fractions; decimals only for presentation",
        "status": "all finite checks passed",
        "asymptotic_examples": asymptotic_checks(),
        "permutation_symmetrization": [
            check_permutation_multiset(6, 4, [0, 1, 2, 3, 6]),
            check_permutation_multiset(7, 5, [0, 1, 2, 3, 6, 7]),
        ],
        "fully_enumerated_lifts": [check_small_lift(4), check_small_lift(5)],
        "limitations": [
            "The general asymptotic theorem is proved in the manuscript, not by these checks.",
            "The Kuperberg--Lovett--Peled theorem is a cited external input.",
            "Full symmetric groups are used only for the two small orbit checks.",
            "No large KLP-based cell is claimed to have been explicitly enumerated.",
        ],
    }
    payload = json.dumps(results, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(payload, encoding="utf-8")
    print(results["status"])
    for entry in results["asymptotic_examples"]:
        values = ", ".join(
            f'n={x["scale_n"]}: {x["n_times_variance_minus_3"]:.10f}'
            for x in entry["finite_laws"]
        )
        print(f'k={entry["k"]}: target {entry["configuration_coefficient_decimal"]:.10f}; {values}')
    for item in results["fully_enumerated_lifts"]:
        print(
            f'k={item["k"]} lift: {item["cell_cardinality"]} points in '
            f'{item["ambient_dimension"]} dimensions; '
            f'{item["forbidden_walsh_coefficients_checked"]} forbidden coefficients vanish'
        )
    if args.output:
        print(f"Saved results to {args.output}")


if __name__ == "__main__":
    main()
