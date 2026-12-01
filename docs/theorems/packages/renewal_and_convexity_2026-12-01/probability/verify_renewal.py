#!/usr/bin/env python3
"""Exact finite checks accompanying renewal_small_balls.tex.

Only the Python standard library is required. All finite distributions,
probabilities, and inequalities use fractions.Fraction. The script checks
finite-prefix identities and bounds for longer *finite* extensions; it does
not pretend that enumeration proves the infinite random-series theorem.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path


def zero(dimension):
    return (F(0),) * dimension


def norm(vector):
    return max(map(abs, vector))


def linear_combination(a, x, b, y):
    return tuple(a * xi + b * yi for xi, yi in zip(x, y))


def add_digit(distribution, digits, weight):
    result = defaultdict(F)
    for x, px in distribution.items():
        for v, pv in digits:
            result[linear_combination(F(1), x, weight, v)] += px * pv
    assert sum(result.values(), F(0)) == 1
    return dict(result)


def affine_step(tail, digits, contraction):
    result = defaultdict(F)
    for z, pz in tail.items():
        for v, pv in digits:
            result[linear_combination(1 - contraction, v, contraction, z)] += pv * pz
    assert sum(result.values(), F(0)) == 1
    return dict(result)


def radial_distribution(distribution):
    result = defaultdict(F)
    for vector, probability in distribution.items():
        result[norm(vector)] += probability
    return dict(result)


def strict_cdf(radial, radius):
    if radius <= 0:
        return F(0)
    return sum((prob for value, prob in radial.items() if value < radius), F(0))


def exact_law_check(name, digits, contractions):
    length = len(contractions)
    dimension = len(digits[0][0])
    assert sum((p for _, p in digits), F(0)) == 1
    a = next(p for v, p in digits if v == zero(dimension))
    maximum = max(norm(v) for v, _ in digits)
    assert 0 < a < 1 and maximum > 0
    nonzero_digits = [(v, p / (1 - a)) for v, p in digits if v != zero(dimension)]

    residuals = [F(1)]
    weights = []
    prefixes = [{zero(dimension): F(1)}]
    for u in contractions:
        weights.append(residuals[-1] * (1 - u))
        residuals.append(residuals[-1] * u)
        prefixes.append(add_digit(prefixes[-1], digits, weights[-1]))
    assert sum(weights, F(0)) + residuals[-1] == 1

    # Construct suffixes independently by normalized affine recursion.
    suffixes = [None] * (length + 1)
    suffixes[length] = {zero(dimension): F(1)}
    first_nonzero_radial = [None] * length
    for j in range(length - 1, -1, -1):
        first_nonzero_radial[j] = radial_distribution(
            affine_step(suffixes[j + 1], nonzero_digits, contractions[j])
        )
        suffixes[j] = affine_step(suffixes[j + 1], digits, contractions[j])
    assert suffixes[0] == prefixes[-1]

    radial_prefixes = [radial_distribution(p) for p in prefixes]
    radii = [maximum * F(n, d) for n, d in
             [(1, 128), (1, 64), (1, 32), (1, 16), (1, 8),
              (1, 4), (1, 2), (3, 4), (1, 1)]]
    decomposition_rows = []
    for radius in radii:
        direct = strict_cdf(radial_prefixes[-1], radius)
        decomposed = a ** length  # The entirely zero finite digit string.
        for j in range(length):
            decomposed += ((1 - a) * a ** j *
                           strict_cdf(first_nonzero_radial[j], radius / residuals[j]))
        assert direct == decomposed
        assert direct >= a ** length
        decomposition_rows.append({"radius": str(radius), "direct": str(direct),
                                   "first_nonzero_sum": str(decomposed)})

    # Compare a short prefix with the longer finite extension just enumerated.
    # Both the infinite-tail-safe bound M R_n and the sharper finite-extension
    # bound M(R_n-R_L) must bracket this longer finite CDF.
    bracket_rows = []
    short_lengths = sorted({1, 2, length // 2, length - 1})
    for n in short_lengths:
        assert 0 <= n < length
        for radius in radii:
            actual = strict_cdf(radial_prefixes[-1], radius)
            for kind, tail_bound in [
                ("universal_remaining_weight_bound", maximum * residuals[n]),
                ("exact_finite_extension_weight_bound", maximum * (residuals[n] - residuals[-1])),
            ]:
                lower = strict_cdf(radial_prefixes[n], radius - tail_bound)
                upper = strict_cdf(radial_prefixes[n], radius + tail_bound)
                assert lower <= actual <= upper
                bracket_rows.append({"prefix_length": n, "extension_length": length,
                                     "radius": str(radius), "bound_kind": kind,
                                     "lower": str(lower), "actual": str(actual),
                                     "upper": str(upper)})

    return {"name": name, "dimension": dimension, "zero_probability": str(a),
            "maximum_digit_norm": str(maximum), "prefix_length": length,
            "contractions": list(map(str, contractions)),
            "remaining_weight": str(residuals[-1]),
            "finite_distribution_states": len(prefixes[-1]),
            "mass_exactly_one": True,
            "forward_and_suffix_distributions_identical": True,
            "first_nonzero_checks": decomposition_rows,
            "finite_tail_bracket_check_count": len(bracket_rows),
            "finite_tail_bracket_examples": bracket_rows[::max(1, len(bracket_rows) // 8)]}


def digit_count_checks():
    rows = []
    for coefficients, expected in [((1, -1), F(1, 2)),
                                   ((1, 1, -1, -1), F(3, 8))]:
        counts = defaultdict(int)
        for bits in product((0, 1), repeat=len(coefficients)):
            counts[sum(c * b for c, b in zip(coefficients, bits))] += 1
        denominator = 2 ** len(coefficients)
        assert F(counts[0], denominator) == expected
        rows.append({"coefficients": coefficients, "integer_counts": dict(counts),
                     "zero_probability": str(expected)})
    vector_labels = [(0, 0)] * 6 + [(1, 0), (0, 1)]
    assert F(vector_labels.count((0, 0)), len(vector_labels)) == F(3, 4)
    rows.append({"name": "two_dimensional_non_bit_derived_law",
                 "equally_likely_labels": vector_labels, "zero_probability": "3/4"})
    return rows


def resolvent_checks():
    # Formal linear combinations of exp(-t) and exp(-(1-r)t).
    # For c=1, the three exact terms in the paper simplify as follows.
    rows = []
    for r in [F(1, 2), F(3, 8), F(1, 4), F(9, 64), F(3, 4)]:
        alpha = 1 - r
        coefficient_exp_minus_t = 1 - r / (1 - alpha)
        coefficient_exp_minus_alpha_t = r / (1 - alpha) + r / alpha
        assert coefficient_exp_minus_t == 0
        assert coefficient_exp_minus_alpha_t == 1 / alpha
        max_numeric_error = 0.0
        for t in (0.0, 0.2, 1.0, 3.0, 10.0):
            rf, af = float(r), float(alpha)
            integral_term = rf * (math.exp(-af * t) - math.exp(-t)) / (1 - af)
            direct = math.exp(-t) + integral_term + rf / af * math.exp(-af * t)
            closed = math.exp(-af * t) / af
            max_numeric_error = max(max_numeric_error, abs(direct - closed))
        assert max_numeric_error < 1e-12
        rows.append({"r": str(r), "alpha": str(alpha),
                     "exp_minus_t_coefficient": str(coefficient_exp_minus_t),
                     "exp_minus_alpha_t_coefficient": str(coefficient_exp_minus_alpha_t),
                     "expected_coefficient": str(1 / alpha),
                     "max_numeric_error": max_numeric_error})
    return rows


def negative_drift_checks():
    rows = []
    for a in (F(1, 2), F(3, 8), F(3, 4)):
        h = -math.log(float(a))
        s = (h + 1) / 2
        lam = min(0.1, (s - h) / (2 * s * s))
        b = math.exp(lam * h) / (1 + lam * s)
        assert h < s < 1 and 0 < b < 1
        rows.append({"a": str(a), "h": h, "s": s, "lambda": lam,
                     "E_exp_lambda_h_minus_sY": b,
                     "meaning": "numeric witness for the uniform-environment Chernoff parameter"})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent / "verification" / "renewal_checks.json")
    args = parser.parse_args()
    contractions = [F(2, 3), F(3, 5), F(4, 7), F(5, 8),
                    F(7, 11), F(5, 9), F(8, 13), F(7, 12)]
    pair_digits = [((F(-1),), F(1, 4)), ((F(0),), F(1, 2)), ((F(1),), F(1, 4))]
    four_digits = [((F(v),), F(p, 16)) for v, p in [(-2, 1), (-1, 4), (0, 6), (1, 4), (2, 1)]]
    vector_digits = [((F(0), F(0)), F(3, 4)),
                     ((F(1), F(0)), F(1, 8)), ((F(0), F(1)), F(1, 8))]
    report = {
        "status": "all checks passed",
        "scope": "Exact finite identities and finite-extension bounds; not a proof or simulation of the infinite theorem.",
        "arithmetic": "fractions.Fraction for all finite distributions, identities, and bracket inequalities",
        "digit_counts": digit_count_checks(),
        "finite_law_checks": [
            exact_law_check("two_divisor_difference", pair_digits, contractions),
            exact_law_check("four_divisor_product_relation", four_digits, contractions[:6]),
            exact_law_check("two_dimensional_zero_atom_three_quarters", vector_digits, contractions[:7]),
        ],
        "resolvent_algebra": resolvent_checks(),
        "negative_drift_numeric_witnesses": negative_drift_checks(),
        "limitations": [
            "No numerical verification establishes an almost-sure infinite-series claim.",
            "The selected rational contractions are deterministic finite test inputs.",
            "No finite prime experiment or shrinking arithmetic resolution is claimed.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "output": str(args.output),
                      "law_checks": len(report["finite_law_checks"]),
                      "first_nonzero_identities": sum(len(r["first_nonzero_checks"]) for r in report["finite_law_checks"]),
                      "finite_extension_brackets": sum(r["finite_tail_bracket_check_count"] for r in report["finite_law_checks"]),
                      "resolvent_parameter_checks": len(report["resolvent_algebra"])}, indent=2))


if __name__ == "__main__":
    main()
