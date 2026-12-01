#!/usr/bin/env python3
"""Run deterministic exact finite checks for the research manuscript.

These checks validate identities and a small reference implementation. They
are neither a proof of the asymptotic running time nor a benchmark of the
imported subquadratic min-plus primitive.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from random import Random
from time import perf_counter

import sympy as sp

from reference_solver import (
    add_vectors,
    brute_force_nonnegative_columns,
    hashed_minplus_reference,
    minplus_reference,
    solve_finite_ilp,
)


def compact_result(result: dict) -> dict:
    omitted = {"state_counts", "reachable_counts"}
    answer = {key: value for key, value in result.items() if key not in omitted}
    if "state_counts" in result:
        answer["max_state_count"] = max(result["state_counts"])
        answer["total_state_count"] = sum(result["state_counts"])
    return answer


def run() -> dict:
    started = perf_counter()
    rng = Random(20261201)
    records = []
    # Compare encoded witnesses with an independently selected explicit argmin.
    convolution_checks = 0
    for _ in range(24):
        left = {(rng.randrange(-3, 4), rng.randrange(-3, 4)): rng.randrange(-9, 10)
                for _ in range(rng.randrange(2, 7))}
        right = {(rng.randrange(-3, 4), rng.randrange(-3, 4)): rng.randrange(-9, 10)
                 for _ in range(rng.randrange(2, 7))}
        direct = minplus_reference(left, right, encoded_witnesses=False)
        encoded = minplus_reference(left, right, encoded_witnesses=True)
        assert encoded == direct
        # The radix linear map is injective on this small entire sum box.
        # p=401, v=(1,25), coordinates in [-6,6]; any difference is in
        # [-12,12]^2, so no nonzero difference has dot product zero mod p.
        targets = set(direct) | {(6, 6), (-6, -6)}
        hashed = hashed_minplus_reference(left, right, targets, 401, (1, 25))
        assert hashed == direct
        convolution_checks += 1
    records.append({"test": "signed_integer_convolution_and_argmin_encoding",
                    "cases": convolution_checks, "passed": True})

    # Nonnegative nonzero columns make feasibility bounded independently of c.
    random_cases = []
    for case_number in range(18):
        rank = 1 if case_number < 9 else 2
        n = rng.randrange(rank + 1, rank + 4)
        columns = [tuple(int(i == j) for i in range(rank)) for j in range(rank)]
        while len(columns) < n:
            a = tuple(rng.randrange(3) for _ in range(rank))
            if any(a):
                columns.append(a)
        A = [[column[i] for column in columns] for i in range(rank)]
        b = [rng.randrange(7) for _ in range(rank)]
        c = [rng.randrange(-5, 6) for _ in range(n)]
        obtained = solve_finite_ilp(A, b, c)
        exhaustive = brute_force_nonnegative_columns(A, b, c)
        assert obtained["status"] == exhaustive["status"]
        assert obtained.get("objective") == exhaustive.get("objective")
        random_cases.append({"A": A, "b": b, "c": c,
                             "result": compact_result(obtained),
                             "exhaustive_objective": exhaustive.get("objective")})
    records.append({"test": "exact_dp_against_exhaustive_enumeration",
                    "cases": len(random_cases), "passed": True,
                    "instances": random_cases})

    # Signed columns allow cancellation, but every zero-sum cycle has negative
    # objective, so the promised finite optimum is explicit.
    A = [[1, -1, 0, 0], [0, 0, 1, -1]]
    b, c = [3, -2], [-3, -5, -7, -11]
    cancellation = solve_finite_ilp(A, b, c)
    assert cancellation["status"] == "optimal"
    assert cancellation["witness"] == [3, 0, 0, 2]
    assert cancellation["objective"] == -31
    records.append({"test": "signed_columns_cancellation_negative_cost",
                    "passed": True, "result": compact_result(cancellation)})

    # A semigroup obstruction is not detected by membership in the column
    # lattice. The first example therefore specifically exercises the DP.
    infeasible_cases = [
        ([[2, 3]], [1], [0, 0]),
        ([[4, 6]], [3], [0, 0]),
        ([[1, 2], [2, 4]], [3, 7], [1, -2]),
    ]
    infeasible_results = []
    for A, b, c in infeasible_cases:
        result = solve_finite_ilp(A, b, c)
        assert result["status"] == "infeasible"
        infeasible_results.append(compact_result(result))
    records.append({"test": "infeasibility_semigroup_lattice_and_rows",
                    "passed": True, "results": infeasible_results})

    # Multiplicities are enormous, but the DAG has only polynomially many
    # layers; expanding individual padded leaves would be impossible.
    large_b = 10 ** 60 + 1
    compressed = solve_finite_ilp([[2, 3]], [large_b], [3, 4])
    expected = [(large_b - 3) // 2, 1]
    assert compressed["witness"] == expected
    assert compressed["objective"] == 3 * expected[0] + 4
    assert compressed["padded_leaf_count"] > 10 ** 60
    assert compressed["witness_dag_entries"] < 10000
    records.append({"test": "rhs_10_pow_60_plus_1_compressed_witness",
                    "passed": True, "result": compact_result(compressed)})

    base_A = [[1, 0, 1, 2], [0, 1, 1, 1]]
    base_b, base_c = [5, 4], [2, -1, 4, 6]
    scale = [42, 105]
    scaled_A = [[scale[i] * x for x in row] for i, row in enumerate(base_A)]
    scaled_b = [scale[i] * x for i, x in enumerate(base_b)]
    first = solve_finite_ilp(base_A, base_b, base_c)
    second = solve_finite_ilp(scaled_A, scaled_b, base_c)
    assert first["status"] == second["status"] == "optimal"
    assert first["objective"] == second["objective"]
    assert first["witness"] == second["witness"]
    assert first["state_counts"] == second["state_counts"]
    records.append({"test": "independent_row_scaling_invariance",
                    "passed": True, "scale": scale,
                    "result": compact_result(first)})

    # The exact-cardinality halving estimate is tested by exhaustive signing
    # on small rational vectors, independently of the DP.
    halving_checks = []
    from itertools import product
    families = [
        [(1, 0), (0, 1), (-1, 0), (0, -1)],
        [(sp.Rational(3, 5), sp.Rational(4, 5)), (1, 0),
         (0, 1), (sp.Rational(-3, 5), sp.Rational(4, 5)), (0, 0), (-1, 0)],
    ]
    for family in families:
        vectors = [sp.Matrix(v) for v in family]
        pair_count = len(vectors) // 2
        total = sum(vectors, sp.zeros(2, 1))
        minimum = None
        for choices in product((0, 1), repeat=pair_count):
            selected = sum((vectors[2 * i + choice] for i, choice in enumerate(choices)),
                           sp.zeros(2, 1))
            error = selected - total / 2
            squared = (error.T * error)[0]
            minimum = squared if minimum is None else min(minimum, squared)
        assert minimum <= 2
        halving_checks.append({"items": len(family), "minimum_squared_error": str(minimum)})
    records.append({"test": "exact_cardinality_halving",
                    "passed": True, "cases": halving_checks})

    return {
        "all_passed": True,
        "seed": 20261201,
        "implementation": "exact rational small-instance validator; naive convolution",
        "not_implemented": ["imported subquadratic min-plus algorithm",
                            "general polynomial-time LP status preprocessing"],
        "elapsed_seconds": round(perf_counter() - started, 6),
        "tests": records,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent.parent / "validation" / "results.json")
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"all_passed": result["all_passed"],
                      "elapsed_seconds": result["elapsed_seconds"],
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
