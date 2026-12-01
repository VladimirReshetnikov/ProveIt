#!/usr/bin/env python3
"""Cross-check the gluing reduction against independent complete enumeration."""

import json
from pathlib import Path
import random

from sympy import Matrix

from gram_factorization import (
    codimension_one_factors_by_gluing, immutable_matrix,
    rectangular_factors_direct, square_factors_by_gluing,
    verify_factor,
)


def run() -> dict:
    cases = [
        ("two_identity", Matrix([[2, 0], [0, 2]]), 1),
        ("three_identity", Matrix([[3, 0], [0, 3]]), 0),
        ("five_identity", Matrix([[5, 0], [0, 5]]), 2),
        ("nonsquare_determinant", Matrix([[2, 1], [1, 2]]), 0),
        ("unimodular", Matrix([[1, 1], [1, 2]]), 1),
    ]
    shear = Matrix([[1, 17], [0, 1]])
    cases.extend([
        ("high_shear_two_identity", shear.T * Matrix.diag(2, 2) * shear, 1),
        ("high_shear_five_identity", shear.T * Matrix.diag(5, 5) * shear, 2),
        ("high_shear_unimodular", shear.T * shear, 1),
    ])
    random_source = random.Random(20261130)
    random_cases = set()
    while len(random_cases) < 30:
        B = Matrix(2, 2, [random_source.randrange(-3, 4) for _ in range(4)])
        if 0 < abs(B.det()) <= 6:
            random_cases.add(immutable_matrix(B.T * B))
    cases.extend((f"seeded_random_{i:02d}", Matrix(G), None)
                 for i, G in enumerate(sorted(random_cases)))

    results = []
    for name, G, expected in cases:
        gluing, details = square_factors_by_gluing(G)
        direct = rectangular_factors_direct(G, G.rows)
        assert gluing == direct, (name, gluing, direct)
        if expected is not None:
            assert len(gluing) == expected, (name, len(gluing), expected)
        assert all(verify_factor(G, B) for B in gluing)
        results.append({"name": name, "gram": immutable_matrix(G),
                        "details": details, "factor_classes": len(gluing),
                        "factors": gluing,
                        "independent_enumeration_agrees": True})

    rectangular_cases = [
        ("norm_two_in_two_rows", [[2]], 2, 1),
        ("norm_three_not_in_two_rows", [[3]], 2, 0),
        ("norm_three_in_three_rows", [[3]], 3, 1),
        ("A2_in_three_rows", [[2, 1], [1, 2]], 3, 1),
        ("unimodular_with_zero_row", [[1, 1], [1, 2]], 3, 1),
    ]
    rectangular = []
    for name, G, rows, expected in rectangular_cases:
        factors = rectangular_factors_direct(G, rows)
        assert len(factors) == expected, (name, factors)
        assert all(verify_factor(Matrix(G), B) for B in factors)
        rectangular.append({"name": name, "gram": G, "rows": rows,
                            "factor_classes": len(factors), "factors": factors})

    codimension_one_cases = [
        ("scalar_two", Matrix([[2]])),
        ("scalar_three", Matrix([[3]])),
        ("scalar_four_nonprimitive", Matrix([[4]])),
        ("scalar_five_duplicate_gluings", Matrix([[5]])),
        ("two_identity", Matrix.diag(2, 2)),
        ("three_identity", Matrix.diag(3, 3)),
        ("five_identity", Matrix.diag(5, 5)),
        ("A2_primitive", Matrix([[2, 1], [1, 2]])),
    ]
    generated_rectangular = set()
    while len(generated_rectangular) < 8:
        B = Matrix(3, 2, [random_source.randrange(-2, 3) for _ in range(6)])
        G = B.T * B
        if 0 < G.det() <= 20:
            generated_rectangular.add(immutable_matrix(G))
    codimension_one_cases.extend(
        (f"generated_rectangular_{i:02d}", Matrix(G))
        for i, G in enumerate(sorted(generated_rectangular)))
    codimension_one = []
    for name, G in codimension_one_cases:
        gluing, details = codimension_one_factors_by_gluing(G)
        direct = rectangular_factors_direct(G, G.rows + 1)
        assert gluing == direct, (name, gluing, direct)
        assert all(verify_factor(G, B) for B in gluing)
        codimension_one.append({
            "name": name, "gram": immutable_matrix(G), "rows": G.rows + 1,
            "details": details, "factor_classes": len(gluing),
            "factors": gluing, "independent_enumeration_agrees": True,
        })

    return {
        "status": "all exact checks passed",
        "square_cases": len(results), "rectangular_cases": len(rectangular),
        "codimension_one_gluing_cases": len(codimension_one),
        "arithmetic": "exact integer and rational arithmetic; no floating point",
        "scope": "small-instance classical validation, not a quantum implementation",
        "coverage": "square and codimension-one gluing versus independent direct complete enumeration",
        "seed": 20261130,
        "square_results": results, "rectangular_results": rectangular,
        "codimension_one_gluing_results": codimension_one,
    }


if __name__ == "__main__":
    report = run()
    destination = Path(__file__).with_name("validation_report.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in {"square_results", "rectangular_results",
                                   "codimension_one_gluing_results"}}, indent=2))
