#!/usr/bin/env python3
"""Exact checks for the last-column substitution and the normalization constant."""
from fractions import Fraction
from math import comb, factorial
from random import Random

import sympy as sp


def check_borders():
    rng = Random(735)
    ii = sp.I
    completed = 0
    for m in range(1, 5):
        for _ in range(5):
            raw = sp.Matrix(m, m, lambda _i, _j: rng.randrange(-2, 3) + ii * rng.randrange(-2, 3))
            a = raw + raw.H
            z = sp.Matrix([rng.randrange(-3, 4) + ii * rng.randrange(-3, 4) for _ in range(m)])
            u = sp.Rational(rng.randrange(-5, 6), 7)
            p = sp.eye(m) + ii * a
            k = sp.expand(1 + (z.H * z)[0])
            w = p * z
            t = sp.expand((z.H * a * z)[0] + k * u)
            assert t.is_real
            h = a.row_join(w).col_join(w.H.row_join(sp.Matrix([[t]])))
            assert h == h.H
            assert sp.expand_complex((sp.eye(m + 1) + ii * h).det() - p.det() * k * (1 + ii * u)).simplify() == 0
            linear_real = p.applyfunc(sp.re).row_join(-p.applyfunc(sp.im)).col_join(
                p.applyfunc(sp.im).row_join(p.applyfunc(sp.re)))
            # The Jacobian of (z,u) -> (w,t) is triangular, with final diagonal k.
            assert linear_real.det() * k == sp.expand_complex(p.det() * p.det().conjugate() * k)
            completed += 1
    return completed


def check_constants():
    # Divide out pi^n. The two factors are the real Wallis and complex radial integrals.
    j = Fraction(1)
    volume = Fraction(1)
    for n in range(1, 101):
        real = Fraction(comb(2 * n - 2, n - 1), 4 ** (n - 1))
        radial = Fraction(factorial(n - 1), factorial(2 * n - 2))
        ratio = real * radial
        assert ratio == Fraction(1, 4 ** (n - 1) * factorial(n - 1))
        j *= ratio
        volume *= Fraction(2, factorial(n - 1))
        assert j * 2 ** (n * n) == volume


if __name__ == "__main__":
    print(f"Exact Gaussian-integer determinant and real Jacobian checks: {check_borders()}")
    check_constants()
    print("Exact normalized Cayley/Haar recurrences: ranks 0 through 100 passed")
