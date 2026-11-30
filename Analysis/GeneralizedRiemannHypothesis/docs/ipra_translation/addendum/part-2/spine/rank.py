#!/usr/bin/env python3
"""Exact rational verifications of (B4), the weakened threshold, and the sign orbit."""
from fractions import Fraction
from itertools import product


def check_terminal_budget():
    # U is the unit and C the charge per completion, measured here in units of b.
    unit, completion = 100, 10 ** 6
    original = Fraction(1, completion)
    improved = Fraction(3 * unit - 1, completion + 10 * unit)
    assert improved == Fraction(299, 1001000) and 290 * original < improved
    # Recheck the signed rearrangement for independent parameter combinations.
    count = 0
    for v, unit, completion, height in product(range(1, 12), (1, 7, 12),
                                              (3, 6, 80), (0, 1, 10, 90)):
        for n in range(1, v + 1):
            r = v - n
            joint = (n + v) * unit + v + 6 * v * unit + r * (completion - height)
            relaxed = r * (completion - height + 10 * unit) - v * (3 * unit - 1)
            assert joint - 11 * n * unit == relaxed
            count += 1
    return count


def check_sign_orbit():
    # v+1=9 permits rational unit vectors. Their sign action is the full group.
    v = 8
    seed = [3] + [1] * 7
    assert sum(x * x for x in seed) == 16
    summed = [[0] * v for _ in range(v)]
    for signs in product((-1, 1), repeat=v):
        u = [s * x for s, x in zip(signs, seed)]
        for i in range(v):
            for j in range(v):
                summed[i][j] += u[i] * u[j]
    m = [[Fraction(v * c, 16 * 2 ** v) for c in row] for row in summed]
    assert all(m[i][j] == 0 for i in range(v) for j in range(v) if i != j)
    eigenvalues = [m[i][i] for i in range(v)]
    assert eigenvalues == [Fraction(9, 2)] + [Fraction(1, 2)] * 7
    variance = sum((x - 1) ** 2 for x in eigenvalues)
    assert variance == Fraction(v * (v - 1), 4)
    # Removing any one coordinate flips only that coordinate of the seed;
    # the actual orbit spans all 8 coordinates by the difference of two labels.
    assert all(x != 0 for x in seed)
    return eigenvalues[0], min(eigenvalues), variance


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"Signed (B4) rearrangement verified at {check_terminal_budget()} parameter tuples.")
    maximum, minimum, variance = check_sign_orbit()
    print(f"All 256 sign matrices summed: min={minimum}, max={maximum}, variance={variance}.")
