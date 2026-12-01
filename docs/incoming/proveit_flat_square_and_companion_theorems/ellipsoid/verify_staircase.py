#!/usr/bin/env python3
"""Verify the staircase obstruction and a unit-length equality example.

Run 'python3 verify_staircase.py' with Python 3.8 or later. Every
verification uses integers or fractions. Only the displayed volume-radius
ratios use floating point arithmetic. No third-party packages are needed.
"""
from fractions import Fraction as F
from math import factorial, isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def subtract(left, right):
    return [a - b for a, b in zip(left, right)]


def inverse_and_determinant(matrix):
    """Gauss-Jordan elimination with rational row operations."""
    n = len(matrix)
    rows = [list(row) + [F(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    determinant = F(1)
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col])
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            determinant = -determinant
        factor = rows[col][col]
        determinant *= factor
        rows[col] = [entry / factor for entry in rows[col]]
        for i in range(n):
            if i == col:
                continue
            factor = rows[i][col]
            rows[i] = [a - factor * b for a, b in zip(rows[i], rows[col])]
    return [row[n:] for row in rows], determinant


def check_staircase(d):
    # Consecutive vertices differ by (1/d) e_i.
    points = [[F(j < i, d) for j in range(d)] for i in range(d + 1)]
    steps = [subtract(q, p) for p, q in zip(points, points[1:])]
    for i, first in enumerate(steps):
        for j, second in enumerate(steps):
            require(dot(first, second) == F(i == j, d * d), "step Gram matrix")

    center = [sum(col) / (d + 1) for col in zip(*points)]
    centered = [subtract(p, center) for p in points]
    covariance = [[sum(p[i] * p[j] for p in centered) / (d + 1)
                   for j in range(d)] for i in range(d)]
    inv, det = inverse_and_determinant(covariance)
    require(det == F(1, d ** (2 * d) * (d + 1) ** (d + 1)), "determinant")

    # The quadratic form of the minimizing ellipsoid is C^{-1}/d.
    for p in centered:
        inv_p = [dot(row, p) for row in inv]
        require(dot(p, inv_p) == d, "simplex vertex is not a contact point")

    lower_squared = d ** d * det
    upper_squared = F(1, (2 ** d * factorial(d)) ** 2)
    require(lower_squared <= upper_squared, "inconsistent volume bounds")
    return float(upper_squared / lower_squared) ** (1 / (2 * d))


def triangle(t):
    """Linear interpolation between the values -1/2,+1/2 at integers."""
    interval = t.numerator // t.denominator
    value = t - interval - F(1, 2)
    return -value if interval % 2 else value


def check_equality_path():
    # Coordinate speeds have magnitudes 12/13, 4/13, 3/13.
    # They form a rational point on the unit sphere.
    widths = [F(12, 13), F(2, 13), F(1, 13)]
    times = sorted({F(k, j) for j in range(1, 4) for k in range(j + 1)})
    points = [[w * triangle(j * t) for j, w in enumerate(widths, 1)]
              for t in times]
    length = F(0)
    for a, b, p, q in zip(times, times[1:], points, points[1:]):
        step = subtract(q, p)
        sq = dot(step, step)
        distance = F(isqrt(sq.numerator), isqrt(sq.denominator))
        require(distance ** 2 == sq and distance == b - a, "segment length")
        length += distance
    for j, (w, axis) in enumerate(zip(widths, zip(*points)), 1):
        require(max(axis) - min(axis) == w, "coordinate span")
        variation = sum(abs(b - a) for a, b in zip(axis, axis[1:]))
        require(variation == j * w, "coordinate variation")
    budget = sum((j * w) ** 2 for j, w in enumerate(widths, 1))
    require(length == 1 and budget == length ** 2, "budget equality")
    values = [sum((2 * j * x) ** 2 for j, x in enumerate(p, 1))
              for p in points]
    require(max(values) == 1 and values[0] == 1, "ellipsoid contact")
    # The full polygon lies inside by convexity.
    print("Equality path: 4 rational segments; length = budget = 1.")
    print("Spans (12/13, 2/13, 1/13); the initial point touches the ellipsoid.")


def main():
    print("Staircase covariance and all simplex contacts, dimensions 1 through 16")
    print(" d    (upper volume / simplex lower volume)^(1/d)")
    for d in range(1, 17):
        ratio = check_staircase(d)
        if d in (1, 2, 3, 4, 8, 16):
            print(f"{d:2}    {ratio:.8f}")
    check_equality_path()


if __name__ == "__main__":
    main()
