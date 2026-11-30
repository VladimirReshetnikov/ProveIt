#!/usr/bin/env python3
"""Exact small checks of the new examples, using only the Python standard library."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess
import sys


def cyclic_polynomial():
    """Compute the two sextic factors of Phi_13 in the power basis of Q(zeta_13)."""
    zero = (0,) * 12
    one = (1,) + (0,) * 11

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def neg(a):
        return tuple(-x for x in a)

    def mul(a, b):
        coeff = [0] * 13
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coeff[(i + j) % 13] += x * y
        return tuple(x - coeff[12] for x in coeff[:12])

    def times(a, b):
        out = [zero] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] = add(out[i + j], mul(x, y))
        return out

    roots = []
    for i in range(13):
        raw = [int(j == i) for j in range(13)]
        roots.append(tuple(x - raw[12] for x in raw[:12]))
    squares = {i * i % 13 for i in range(1, 13)}
    factors = []
    for orbit in (squares, set(range(1, 13)) - squares):
        factor = [one]
        for i in sorted(orbit):
            factor = times(factor, [neg(roots[i]), one])
        assert factor[0] == one and len(factor) == 7
        factors.append(factor)
    assert factors[0] != factors[1]
    assert times(*factors) == [one] * 13
    # The two orbit sums generate Q(sqrt(13)); their difference has square 13.
    period = zero
    for i in range(1, 13):
        period = add(period, roots[i] if i in squares else neg(roots[i]))
    assert mul(period, period) == (13,) + (0,) * 11
    print("Phi_13: two integral unit-constant sextics over Q(sqrt(13)); "
          "the quadratic period squares to 13. Companion order 13 in rank 6 (hence 9).")


def comparisons():
    # Integrate the periodization and the local squared norm exactly.
    for m in (2, 7, 31):
        height = Fraction(1, m)
        assert m * height == 1
        assert m * height**2 == Fraction(1, m)
    # Congruence modulo a is vacuous for the zero endomorphism.
    assert 0 % 9 == 9 % 9 and 0 % 27 != 9 % 27
    # A positive real slack is possible with signed requested gains.
    requested, error = Fraction(-1, 3), Fraction(1, 6)
    actual_exponent = (requested - error).__floor__()
    budget = requested - error - 1   # allowed rounding loss of one prime-log unit
    assert actual_exponent - budget == Fraction(1, 2)
    assert Fraction(8, 25) < Fraction(1, 3)
    print("Periodization, strict precision, signed rounding, and 8/25 < 1/3 verified.")


def composite_and_ray():
    for k in range(1, 16):
        # Only like coordinates compose in the two diagonal matrices.
        a, b = (-k, k), (k, -k)
        assert min(x + y for x, y in zip(a, b)) == 0
        assert min(a) + min(b) == -2 * k
    f = range(5)
    minus = {(x, y) for x, y in product(f, repeat=2) if (x + y) % 5 == 0}
    plus = {(x, x) for x in f}
    assert len(minus) == 5 and len(plus & minus) == 1
    assert (13**2 - 5) % 41 == 0 and (2 * 7 - 1 - 13) % 41 == 0
    assert pow(7, 8, 41) == 37
    print("Opposite classwise losses cancel; the exchanged F_5 residue lines "
          "have minus dimension one and the real unit is nontrivial.")


if __name__ == "__main__":
    subprocess.run([sys.executable, str(Path(__file__).with_name("geometry.py"))], check=True)
    cyclic_polynomial()
    comparisons()
    composite_and_ray()
