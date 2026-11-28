"""Certify the scalar bounds for the Gram section over the full real range T >= 4.

Uses exact coefficient arithmetic on Laurent polynomials. Each expression is
multiplied by a nonnegative power of T and shifted by T = 4 + s. Nonnegative
coefficients then certify the inequality for every s >= 0. No third-party
packages are needed.
"""

from fractions import Fraction
from math import comb


def certify(name, terms):
    """Each pair is (exponent, coefficient) in the nonnegative difference."""
    offset = max(0, -min(exp for exp, _ in terms))
    degree = max(exp + offset for exp, _ in terms)
    coefficients = [Fraction(0) for _ in range(degree + 1)]
    for exp, coefficient in terms:
        power = exp + offset
        for k in range(power + 1):
            coefficients[k] += coefficient * comb(power, k) * 4 ** (power - k)
    assert all(value >= 0 for value in coefficients), (name, coefficients)
    print(f"{name:24} degree {degree:2}, minimum coefficient {min(coefficients)}")


checks = {
    "argument": [(1, 2), (1, -1), (-4, -1)],
    "inverse": [(1, 2), (1, -1), (-2, -1)],
    "square root": [(0, 2), (0, -1), (-1, -1)],
    "inverse square root": [(1, 2), (1, -1), (1, -1)],
    "coefficients": [(5, 1), (0, -2), (2, -32)],
    "frame": [(7, 1), (6, -2), (1, -6)],
    "dual term": [(14, 1), (1, -2), (2, -4), (12, -1), (13, -2)],
    "section": [(15, 1), (14, -1), (7, -1), (0, -3)],
    "old section bound": [(18, 1), (15, -1)],
    "old derivative bound": [(25, 1), (19, -1)],
}

for label, diff in checks.items():
    certify(label, diff)
