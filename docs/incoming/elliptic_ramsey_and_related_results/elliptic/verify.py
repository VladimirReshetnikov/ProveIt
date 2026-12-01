"""Reproduce polynomial and finite-field checks for the elliptic Ramsey paper.

Run with Python 3 and SymPy.
Every assertion is exact. Finite-field checks illustrate the formulas and ranks.
The elliptic_ramsey.tex proofs establish the universally quantified conclusions.
"""
import json
from pathlib import Path

import sympy as sp

s, t, y, z, a, b, w, U, D = sp.symbols("s t y z a b w U D")
relations = [y * y - s**3 - a * s - b, z * z - t**3 - a * t - b]
ideal = sp.groebner(relations, y, z, s, t, a, b)


def reduce_curve(polynomial):
    return sp.expand(ideal.reduce(sp.expand(polynomial))[1])


summation_polynomial = (
    (s - t)**2 * w * w
    - 2 * ((s + t) * (s * t + a) + 2 * b) * w
    + (s * t - a)**2 - 4 * b * (s + t)
)
minus_numerator = (y - z)**2 - (s + t) * (s - t)**2
plus_numerator = (y + z)**2 - (s + t) * (s - t)**2
for numerator in (minus_numerator, plus_numerator):
    polynomial_in_w = sp.Poly(summation_polynomial, w)
    cleared_substitution = sum(
        coefficient * numerator**monomial[0] * ((s - t)**2)**(2 - monomial[0])
        for monomial, coefficient in polynomial_in_w.terms()
    )
    assert reduce_curve(cleared_substitution) == 0
assert reduce_curve(
    minus_numerator + plus_numerator - 2 * ((s + t) * (s * t + a) + 2 * b)
) == 0
# The root sum above is normalized by (s-t)^2.
assert reduce_curve(
    minus_numerator * plus_numerator
    - ((s * t - a)**2 - 4 * b * (s + t)) * (s - t)**2
) == 0

certificate_polynomial = (
    U * U * (s - t)**2
    - 2 * U * D * ((s + t) * (s * t + a) + 2 * b)
    + D * D * ((s * t - a)**2 - 4 * b * (s + t))
)
assert sp.expand(
    certificate_polynomial.subs({D: 0, U: 4 * y * y})
    - 16 * y**4 * (s - t)**2
) == 0
assert sp.Poly(certificate_polynomial, s, t).degree(s) == 2
assert sp.Poly(certificate_polynomial, s, t).degree(t) == 2

prime_modulus = 101
curve_a = 0
curve_b = -2


def inverse_mod(value):
    return pow(value % prime_modulus, -1, prime_modulus)


def add_points(left_point, right_point):
    """Add finite-field curve points, with None representing the origin."""
    if left_point is None:
        return right_point
    if right_point is None:
        return left_point

    left_x, left_y = left_point
    right_x, right_y = right_point
    if left_x == right_x and (left_y + right_y) % prime_modulus == 0:
        return None

    if left_point == right_point:
        slope = (3 * left_x * left_x + curve_a) * inverse_mod(2 * left_y)
    else:
        slope = (right_y - left_y) * inverse_mod(right_x - left_x)
    slope %= prime_modulus
    result_x = (slope * slope - left_x - right_x) % prime_modulus
    result_y = (slope * (left_x - result_x) - left_y) % prime_modulus
    return result_x, result_y


def multiply_point(multiplier, point):
    result = None
    for _ in range(multiplier):
        result = add_points(result, point)
    return result


def rank_mod(matrix):
    """Compute rank by Gaussian elimination modulo the fixed prime."""
    rows = [row[:] for row in matrix]
    pivot_row = 0
    for column in range(len(rows[0])):
        selected_row = next(
            (index for index in range(pivot_row, len(rows))
             if rows[index][column] % prime_modulus),
            None,
        )
        if selected_row is None:
            continue

        rows[pivot_row], rows[selected_row] = rows[selected_row], rows[pivot_row]
        scale = inverse_mod(rows[pivot_row][column])
        rows[pivot_row] = [value * scale % prime_modulus for value in rows[pivot_row]]
        for index in range(len(rows)):
            if index != pivot_row:
                scale = rows[index][column]
                rows[index] = [
                    (value - scale * pivot_value) % prime_modulus
                    for value, pivot_value in zip(rows[index], rows[pivot_row])
                ]
        pivot_row += 1
    return pivot_row


points = [
    (x_coordinate, y_coordinate)
    for x_coordinate in range(prime_modulus)
    for y_coordinate in range(prime_modulus)
    if (y_coordinate**2 - x_coordinate**3 - curve_a * x_coordinate - curve_b)
    % prime_modulus == 0
]
base_point = (3, 5)
labels = [multiply_point(index, base_point) for index in range(1, 10)]
assert len(set(labels)) == 9 and None not in labels
found_example = None
for left_point in points:
    for right_point in points:
        if (left_point[0] == right_point[0]
                or multiply_point(2, left_point) == multiply_point(2, right_point)):
            continue
        parameter_pairs = []
        for label in labels:
            translated_left = add_points(left_point, label)
            translated_right = add_points(right_point, label)
            if translated_left is None or translated_right is None:
                break
            parameter_pairs.append((translated_left[0], translated_right[0]))
        if len(parameter_pairs) != 9:
            continue

        evaluation_matrix = [
            [left**s_degree * right**t_degree % prime_modulus
             for s_degree in range(3) for t_degree in range(3)]
            for left, right in parameter_pairs
        ]
        matrix_rank = rank_mod(evaluation_matrix)
        if matrix_rank != 8:
            continue

        denominator_value = (left_point[0] - right_point[0])**2 % prime_modulus
        numerator_value = (
            (left_point[1] + right_point[1])**2
            - (left_point[0] + right_point[0]) * denominator_value
        ) % prime_modulus
        specialized_polynomial = sp.Poly(
            certificate_polynomial.subs({
                U: numerator_value, D: denominator_value, a: curve_a, b: curve_b,
            }),
            s, t,
        )
        kernel_coefficients = [
            int(specialized_polynomial.coeff_monomial(s**s_degree * t**t_degree))
            % prime_modulus
            for s_degree in range(3) for t_degree in range(3)
        ]
        assert any(kernel_coefficients)
        assert all(
            sum(entry * coefficient for entry, coefficient in zip(row, kernel_coefficients))
            % prime_modulus == 0
            for row in evaluation_matrix
        )
        found_example = {
            "prime": prime_modulus,
            "curve": [curve_a, curve_b],
            "left": left_point,
            "right": right_point,
            "labels": labels,
            "paired_parameters": parameter_pairs,
            "evaluation_matrix_rank": matrix_rank,
            "kernel_coefficients_monomials_s_i_t_j": kernel_coefficients,
        }
        break
    if found_example:
        break
assert found_example is not None
report = {
    "symbolic_chord_roots": "PASS",
    "symbolic_double_diagonal": "PASS",
    "bidegree": "(2,2)",
    "finite_field_example": found_example,
}
Path(__file__).with_name("verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
