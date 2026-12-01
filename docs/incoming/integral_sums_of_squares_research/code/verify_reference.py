#!/usr/bin/env python3
"""Run exact checks of the small-instance Gram-factorization reference.

Writes verification_results.json beside this file.  These tests validate
finite examples and the reduction's bookkeeping, not the upstream quantum
theorem and not an implementation of its running-time bound.
"""
from __future__ import annotations

from dataclasses import asdict
from itertools import product
from math import isqrt
from pathlib import Path
import json
import platform

import sympy as sp

from gram_reference import (
    Limits, ReferenceLimit, Stats, cubic_basis_exact, discriminant_group,
    fixed_excess_factor, isotropic_subgroups, matrix_json, minimum_factor,
    overlattice_basis,
)


def e8_gram() -> sp.Matrix:
    # E8 tree with arm lengths 1,2,4: chain 0--...--6 and 7 attached to 2.
    G = 2 * sp.eye(8)
    for i, j in [(i, i + 1) for i in range(6)] + [(2, 7)]:
        G[i, j] = G[j, i] = -1
    assert G.det() == 1
    return G


def d8_gram() -> sp.Matrix:
    E = sp.eye(8)
    B = sp.Matrix.hstack(*(E[:, i] - E[:, i + 1] for i in range(7)),
                        E[:, 6] + E[:, 7])
    G = B.T * B
    assert G.det() == 4
    return G


def scalar_minimum_by_bruteforce(a: int) -> int:
    # Independent scalar comparison, with no lattice or gluing calculations.
    for rows in range(1, 5):
        if any(sum(x * x for x in v) == a
               for v in product(range(isqrt(a) + 1), repeat=rows)):
            return rows
    raise AssertionError("Four-square enumeration unexpectedly failed.")


def main() -> None:
    results: dict = {
        "description": "Exact classical reference checks; no quantum code executed.",
        "python_version": platform.python_version(),
        "sympy_version": sp.__version__,
        "checks": [],
    }
    checks: list[dict] = results["checks"]

    for a in [1, 2, 3, 4, 5, 6, 8, 9, 10]:
        G = sp.Matrix([[a]])
        B, report = minimum_factor(G)
        expected = scalar_minimum_by_bruteforce(a)
        assert B is not None and B.T * B == G and B.rows == expected
        checks.append({"name": f"scalar_{a}", "gram": matrix_json(G),
                       "factor": matrix_json(B), "independent_minimum": expected,
                       **report})

    for a, expected in [(2, False), (3, False), (4, True), (9, True)]:
        G = sp.Matrix([[a]])
        B = fixed_excess_factor(G, 0)
        assert (B is not None) == expected
        checks.append({"name": f"square_factor_scalar_{a}", "exists": expected,
                       "factor": matrix_json(B)})

    # 3 is not a sum of two integer squares; this tests the negative gluing case.
    assert fixed_excess_factor(sp.Matrix([[3]]), 1) is None
    checks.append({"name": "scalar_3_two_rows_impossible", "exists": False})

    A2 = sp.Matrix([[2, -1], [-1, 2]])
    B, report = minimum_factor(A2)
    assert B is not None and B.T * B == A2 and B.rows == 3
    checks.append({"name": "A2", "gram": matrix_json(A2), "factor": matrix_json(B),
                   "independent_minimum_reason":
                       "Two rows would force det(A2) to be an integer square; a three-row factor is displayed.",
                   **report})

    shear = sp.Matrix([[1, 10**6], [0, 1]])
    sheared = shear.T * A2 * shear
    B, report = minimum_factor(sheared)
    assert B is not None and B.T * B == sheared and B.rows == 3
    checks.append({"name": "A2_shear_one_million", "gram": matrix_json(sheared),
                   "factor": matrix_json(B), "unimodular_shear": matrix_json(shear),
                   **report})

    E8 = e8_gram()
    B, report = minimum_factor(E8)
    assert B is None
    assert report["stats"]["even_unimodular_rejections"] == 1
    checks.append({"name": "E8_has_no_integer_gram_factor", "gram": matrix_json(E8),
                   "independent_reason":
                       "D=1 forces at most eight nonzero rows; a square factor would be unimodular and make E8 cubic, contradicted by evenness.",
                   **report})

    # All three integral unimodular extensions of D8: one cubic and two even.
    D8 = d8_gram()
    limits = Limits()
    q, group = discriminant_group(D8, limits)
    subgroups = list(isotropic_subgroups(D8, q, group, limits))
    assert q == 4 and len(group) == 4 and len(subgroups) == 3
    cubic_count, even_count = 0, 0
    extension_records = []
    for generators in subgroups:
        C, F = overlattice_basis(D8, q, generators)
        stats = Stats()
        U = cubic_basis_exact(F, limits, stats)
        is_even = all(int(F[i, i]) % 2 == 0 for i in range(F.rows))
        even_count += int(is_even)
        cubic_count += int(U is not None)
        extension_records.append({"generators_mod_4": [list(g) for g in generators],
                                  "determinant": int(F.det()), "even": is_even,
                                  "cubic": U is not None, "stats": asdict(stats)})
    assert cubic_count == 1 and even_count == 2
    B, report = minimum_factor(D8)
    assert B is not None and B.T * B == D8 and B.rows == 8
    checks.append({"name": "D8_three_unimodular_extensions", "gram": matrix_json(D8),
                   "extensions": extension_records, "cubic_count": cubic_count,
                   "even_count": even_count, "factor": matrix_json(B), **report})

    # Boundaries are explicit: an unsearched dimension must not become a NO.
    try:
        minimum_factor(sp.Matrix([[7]]), Limits(max_excess=1))
    except ReferenceLimit:
        pass
    else:
        raise AssertionError("A truncated search incorrectly reported completion.")
    checks.append({"name": "truncated_search_raises_reference_limit", "passed": True})

    # The Cauchy--Binet support bound is attained for the displayed representation.
    B = sp.Matrix([[1], [1], [1]])
    D = int((B.T * B).det())
    assert B.rows == B.cols + D - 1
    checks.append({"name": "support_bound_equality", "factor": matrix_json(B),
                   "rank": B.cols, "determinant": D, "nonzero_rows": B.rows})

    results["checks_passed"] = len(checks)
    results["all_passed"] = True
    output = Path(__file__).with_name("verification_results.json")
    output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: {len(checks)} exact checks. Results: {output.name}")


if __name__ == "__main__":
    main()

