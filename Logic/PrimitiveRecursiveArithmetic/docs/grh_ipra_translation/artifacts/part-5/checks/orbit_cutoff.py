"""Exact low-dimensional checks for the orbital cutoff and rotation formulas."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def multiply(left, right):
    """Coordinates (12, 23, 13) in the upper unitriangular group of size 3."""
    a, b, c = left
    x, y, z = right
    return a + x, b + y, c + z + a * y


def height_sq(point):
    return 3 + sum(x * x for x in point)


def orbit_in_ball(point, bound):
    """All integer translates of point of squared Frobenius norm at most bound."""
    x, y, z = point
    radius = 1 + isqrt(int(bound))
    for a in range(-int(x) - radius - 1, -int(x) + radius + 2):
        for b in range(-int(y) - radius - 1, -int(y) + radius + 2):
            offset = z + a * y
            for c in range(-int(offset) - radius - 1, -int(offset) + radius + 2):
                translated = multiply((a, b, c), point)
                if height_sq(translated) <= bound:
                    yield translated


def partition(point):
    # Squaring the height gives rational arithmetic and the same partition proof.
    minimum = min(map(height_sq, orbit_in_ball(point, height_sq(point))))
    weights = {}
    for other in orbit_in_ball(point, 2 * minimum):
        weight = 2 * minimum - height_sq(other)
        if weight > 0:
            weights[other] = weight
    denominator = sum(weights.values())
    assert denominator >= minimum
    return {other: value / denominator for other, value in weights.items()}


def gaussian_multiply(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def modulus_sq_of_polynomial(coefficients, z):
    real, imag = Q(0), Q(0)
    for coefficient in reversed(coefficients):
        real, imag = gaussian_multiply((real, imag), z)
        real += coefficient
    return real * real + imag * imag


def check():
    # This pair of shifts does not commute.
    assert multiply((1, 0, 0), (0, 1, 0)) != multiply((0, 1, 0), (1, 0, 0))
    point = Q(1, 3), Q(-1, 4), Q(2, 7)
    weights = partition(point)
    assert sum(weights.values()) == 1
    for shift in product(range(-1, 2), repeat=3):
        assert partition(multiply(shift, point)) == weights
    # Characteristic polynomial det(t+Y) for a hyperbolic 2x2 boost with
    # diagonal 5/3, off-diagonal 4/3, and an extra eigenvalue 1.
    coefficients = (Q(1), Q(13, 3), Q(13, 3), Q(1))
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    values = [modulus_sq_of_polynomial(coefficients, root) for root in roots]
    assert sum(values) / 4 == sum(c * c for c in coefficients)
    chart_weights = [max(Q(0), value - Q(1, 4)) for value in values]
    assert min(chart_weights) == 0
    assert sum(chart_weights) >= Q(3, 4)
    assert sum(w / sum(chart_weights) for w in chart_weights) == 1
    print(f"cutoff: {len(weights)} active translates, total 1, 27 recenterings")
    print(f"Cayley polynomials: squared moduli {', '.join(map(str, values))}")


if __name__ == "__main__":
    check()
