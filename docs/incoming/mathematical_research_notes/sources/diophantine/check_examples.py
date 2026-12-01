#!/usr/bin/env python3
"""Exact finite checks of the geometric formulas in integral_orbits.tex.

The sample circuit consists of y - x*x and t*x. Its integer zeros form
a parabola at t=0 and just the origin at t=1,2. This is an example of
the construction, independent of the universal single-fold polynomial.
"""
from itertools import combinations_with_replacement, product
from math import gcd, prod

COEFFICIENTS = (3, 3, 3, 3, 12)
MONOMIALS = [m for m in combinations_with_replacement(range(3), 4)
             if m != (0, 0, 0, 0)] + [(0, 0, 0, 0)]


def affine_zero(t, x, y):
    return y == x * x and t * x == 0


def form_and_gradient(t, a):
    h, x, y = a
    residual = h * y - x * x
    linear = t * h * x
    value = h**4 + 2 * (residual**2 + linear**2)
    gradient = (
        4 * h**3 + 4 * (residual * y + linear * t * x),
        4 * (-2 * residual * x + linear * t * h),
        4 * residual * h,
    )
    return value, gradient


def q(u):
    return 2 * u**2 + u


def fiber_value(t, a, w):
    return form_and_gradient(t, a)[0] + sum(
        c * q(u) for c, u in zip(COEFFICIENTS, w)
    )


def homogeneous_zero(t, a):
    h, x, y = a
    return abs(h) == 1 and affine_zero(t, h * x, h * y)


def sheared_monomials(t, a):
    values = {m: prod(a[index] for index in m) for m in MONOMIALS}
    # H = h^4 + 2 (hy - x^2)^2 + 2 (thx)^2, using monomial coordinates.
    last = (
        values[0, 0, 0, 0] + 2 * values[0, 0, 2, 2]
        - 4 * values[0, 1, 1, 2] + 2 * values[1, 1, 1, 1]
        + 2 * t**2 * values[0, 0, 1, 1]
    )
    return [values[m] for m in MONOMIALS[:-1]] + [last]


def check_projective_and_affine(t):
    box = range(-3, 4)
    primitive_count = 0
    lattice_count = 0
    equation_count = 0
    for a in product(box, repeat=3):
        form, grad = form_and_gradient(t, a)
        encoded = homogeneous_zero(t, a)
        assert (form == 1) == encoded
        if gcd(*a) == 1:
            primitive_count += 1
            coords = sheared_monomials(t, a)
            assert gcd(*coords) == 1
            assert coords[-1] == form
            in_chart = coords[-1] != 0 and all(
                u % coords[-1] == 0 for u in coords[:-1]
            )
            assert in_chart == encoded
            lattice_count += in_chart
        for w in product((-1, 0, 1), repeat=5):
            value = fiber_value(t, a, w)
            assert (value == 1) == (encoded and not any(w))
            dw = [c * (4 * u + 1) for c, u in zip(COEFFICIENTS, w)]
            lhs = 2 * sum(ai * di for ai, di in zip(a, grad))
            lhs += sum((4 * u + 1) * di for u, di in zip(w, dw))
            assert lhs == 8 * value + 24
            equation_count += 1
    print(f"t={t}: {primitive_count} primitive representatives, "
          f"{lattice_count} hits (both signs), {equation_count} affine/Jacobian checks")


def check_smooth_reductions(t, p):
    """Exhaust all possible singular points over F_p by first requiring dw=0."""
    stationary_factors = [
        [u for u in range(p) if c * (4 * u + 1) % p == 0]
        for c in COEFFICIENTS
    ]
    stationary_values = {
        sum(c * q(u) for c, u in zip(COEFFICIENTS, w)) % p
        for w in product(*stationary_factors)
    }
    for a in product(range(p), repeat=3):
        form, grad = form_and_gradient(t, a)
        if all(value % p == 0 for value in grad):
            assert (1 - form) % p not in stationary_values


def main():
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    for t in (0, 1, 2):
        check_projective_and_affine(t)
        for p in primes:
            check_smooth_reductions(t, p)
    print("No singular point over the eight tested prime fields for any sample.")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
