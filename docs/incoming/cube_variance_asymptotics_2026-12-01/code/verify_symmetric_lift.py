#!/usr/bin/env python3
"""Exact supporting checks for the complement-symmetry corollary.

Checks symmetric eight-node laws and one complete small lifted cell.
The latter's entire Walsh expansion is computed sparsely from its exact
indicator factorization, so no claim is made to enumerate the 2^25
ambient cube points.  This verifies finite examples, not the asymptotic
theorem or the external small-permutation-family existence theorem.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb
from pathlib import Path

from verify_barycentric import integer_barycentric_weights, moments_and_variance


def symmetric_law_checks() -> list[dict]:
    out = []
    for n in (100, 1000, 10000):
        r3 = round(F(3, 2) + F(n, 4))
        if r3 % 2:
            r3 += 1
        r4 = round(F(3, 2) + F(n, 2))
        if r4 % 2 == 0:
            r4 += 1
        raw = [3 - r4, 3 - r3, 0, 1, 2, 3, r3, r4]
        nodes = [x - raw[0] for x in raw]
        assert all((b - a) % 2 for a, b in zip(nodes, nodes[1:]))
        assert nodes[-1] % 2 == 1
        assert all(a + b == nodes[-1] for a, b in zip(nodes, reversed(nodes)))
        weights = integer_barycentric_weights(nodes)
        assert weights == list(reversed(weights))
        variance = moments_and_variance(nodes, weights, 7)
        out.append({
            "scale_n": n,
            "odd_span": nodes[-1],
            "nodes": nodes,
            "integer_weights": weights,
            "reflection_symmetry_exact": True,
            "alternating_moments_0_through_6_zero": True,
            "sign_sum_variance_exact": str(4 * variance),
            "n_times_variance_minus_3": float(n * (4 * variance - 3)),
            "asymptotic_configuration_coefficient": 18,
        })
    return out


def raw_block_checks() -> dict:
    b = 8
    whole = (1 << b) - 1
    for z in range(1 << b):
        assert z.bit_count() % 2 == (whole ^ z).bit_count() % 2
    fixed_sets = 0
    for j in range(7):
        for positions in combinations(range(b), j):
            fixed_sets += 1
            mask = sum(1 << p for p in positions)
            counts = Counter((z & mask, z.bit_count() % 2) for z in range(1 << b))
            for pattern, _ in counts:
                assert counts[pattern, 0] == counts[pattern, 1]
    return {
        "block_size": b,
        "all_256_raw_words_checked": True,
        "parity_unchanged_by_complement": True,
        "fixed_coordinate_sets_checked": fixed_sets,
        "label_balanced_after_fixing_any_at_most_6_raw_bits": True,
    }


def multiply_walsh(left: dict[int, F], right: dict[int, F]) -> dict[int, F]:
    out = defaultdict(F)
    for a, ca in left.items():
        for b, cb in right.items():
            out[a ^ b] += ca * cb
    return {mask: coefficient for mask, coefficient in out.items() if coefficient}


def evaluate_walsh(expansion: dict[int, F], word: int) -> F:
    return sum(
        coefficient * (-1 if (word & mask).bit_count() % 2 else 1)
        for mask, coefficient in expansion.items()
    )


def complete_small_symmetric_lift() -> dict:
    # d=9, k=7, M_x=1+[x_0=x_1] has polynomial degree two=d-k.
    d, k, block = 9, 7, 8
    dimension = d + 2 * block
    full_mask = (1 << dimension) - 1
    raw_mask = (1 << block) - 1
    multiplicities = {
        x: 1 + int((x & 1) == ((x >> 1) & 1)) for x in range(1 << d)
    }
    assert all(multiplicities[x] == multiplicities[((1 << d) - 1) ^ x]
               for x in multiplicities)

    cell = []
    for x, count in multiplicities.items():
        for z in range(1 << block):
            label = z.bit_count() % 2
            if label < count:
                cell.append(x | (z << d) | ((raw_mask ^ z) << (d + block)))
    cell_set = set(cell)
    assert len(cell_set) == len(cell)
    assert all(full_mask ^ word in cell_set for word in cell)
    assert len(cell) == (1 << (block - 1)) * sum(multiplicities.values())

    # Exact identity:
    # 1_C = E * ((1+g)/2 + (1-g) chi_all_raw / 2),
    # E=prod_i (1-chi_z_i chi_w_i)/2, g=(1+chi_x0 chi_x1)/2.
    pair_filter = {0: F(1)}
    for i in range(block):
        pair = (1 << (d + i)) | (1 << (d + block + i))
        pair_filter = multiply_walsh(pair_filter, {0: F(1, 2), pair: -F(1, 2)})
    base_pair = 3
    all_raw = raw_mask << d
    acceptance = {
        0: F(3, 4),
        base_pair: F(1, 4),
        all_raw: F(1, 4),
        all_raw ^ base_pair: -F(1, 4),
    }
    expansion = multiply_walsh(pair_filter, acceptance)
    degree = max(mask.bit_count() for mask in expansion)
    assert degree == dimension - k == 18
    assert all(mask.bit_count() % 2 == 0 for mask in expansion)
    assert expansion[0] == F(len(cell), 1 << dimension)
    assert sum(c * c for c in expansion.values()) == expansion[0]

    # Independent evaluations of the exact sparse representation at a fixed
    # selection of both cell and ambient points; no ambient exhaustive claim.
    probes = set(cell[::max(1, len(cell) // 128)])
    probes.update((i * 104729) & full_mask for i in range(256))
    for word in probes:
        assert evaluate_walsh(expansion, word) == int(word in cell_set)

    histogram = Counter(word.bit_count() for word in cell)
    expected = Counter()
    for x, count in multiplicities.items():
        expected[x.bit_count() + block] += (1 << (block - 1)) * count
    assert histogram == expected
    assert all(histogram[r] == histogram[dimension - r] for r in histogram)
    mean = F(sum(r * count for r, count in histogram.items()), len(cell))
    variance = F(sum(r * r * count for r, count in histogram.items()), len(cell)) - mean * mean
    assert mean == F(dimension, 2)
    return {
        "base_dimension": d,
        "cancellation_order": k,
        "base_multiplicity": "M_x=1+[x_0=x_1], complement invariant",
        "even_label_block_size": block,
        "odd_ambient_dimension": dimension,
        "cell_cardinality": len(cell),
        "whole_cell_enumerated": True,
        "ambient_cube_exhaustively_enumerated": False,
        "complement_symmetry_checked_on_every_cell_point": True,
        "complete_sparse_walsh_expansion_computed": True,
        "nonzero_walsh_terms": len(expansion),
        "exact_walsh_degree": degree,
        "forbidden_coefficients_absent_from_complete_expansion": sum(comb(dimension, j) for j in range(k)),
        "all_odd_walsh_degrees_absent": True,
        "independent_indicator_evaluation_probes": len(probes),
        "parseval_and_constant_coefficient_exact": True,
        "weight_enumerator_identity_exact": True,
        "mean_exact": str(mean),
        "sign_sum_variance_exact": str(4 * variance),
        "scope": "finite mechanism check; this cell is not claimed variance-optimal",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {
        "status": "all symmetry checks passed",
        "arithmetic": "exact integers and fractions; decimals only for presentation",
        "symmetric_eight_node_laws": symmetric_law_checks(),
        "even_parity_block": raw_block_checks(),
        "symmetric_lift": complete_small_symmetric_lift(),
        "limitations": [
            "The general asymptotic theorem is proved in the manuscript, not by these checks.",
            "No KLP permutation family or asymptotically optimal large cell is explicitly constructed here.",
        ],
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(result["status"])
    for law in result["symmetric_eight_node_laws"]:
        print(f'n={law["scale_n"]}: n(4Var-3)={law["n_times_variance_minus_3"]:.10f}; target=18')
    lift = result["symmetric_lift"]
    print(f'{lift["cell_cardinality"]} points in dimension {lift["odd_ambient_dimension"]}; '
          f'exact Walsh degree {lift["exact_walsh_degree"]}; '
          f'{lift["nonzero_walsh_terms"]} terms in complete sparse expansion')
    print(f'Complement symmetry exact; {lift["forbidden_coefficients_absent_from_complete_expansion"]} '
          'forbidden coefficients absent')


if __name__ == "__main__":
    main()
