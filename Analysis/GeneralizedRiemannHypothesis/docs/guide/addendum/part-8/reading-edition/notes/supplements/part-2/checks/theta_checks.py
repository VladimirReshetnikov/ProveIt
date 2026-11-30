#!/usr/bin/env python3
"""Exact finite examples for the four-square and class-average arguments."""

from fractions import Fraction
from itertools import product
from math import gcd


def valuation(x, p):
    """The p-adic valuation of a nonzero rational."""
    x = Fraction(x)
    if not x:
        return float("inf")
    a, b = abs(x.numerator), x.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def four_square_test():
    # Finite reductions illustrate the compactness argument, including p=2.
    count = 0
    for p, power in [(2, 4), (3, 3), (5, 2), (7, 2)]:
        modulus = p**power
        squares = {x*x % modulus for x in range(modulus)}
        sums2 = {(a+b) % modulus for a in squares for b in squares}
        assert any((-1-s) % modulus in sums2 for s in sums2)
        count += 1
    return count


def averaging_test():
    # Full character table of (Z/2Z)^r, including the case p divides its order.
    cases = 0
    for dimension in [1, 2, 3]:
        n = 2**dimension
        for offset in range(4):
            values = [Fraction((2*i + 1)*(-1)**i + offset, i+1) for i in range(n)]
            means = [
                sum((-1)**((character & i).bit_count()) * value
                    for i, value in enumerate(values)) / n
                for character in range(n)
            ]
            assert sum(means) == values[0]
            for p in [2, 3, 5, 7]:
                assert min(valuation(a, p) for a in means) <= valuation(values[0], p)
                cases += 1
    assert sum([1, -1])/2 == 0
    return cases


def multiplicity_test():
    # The two coprime frame lengths must pay the prescribed base multiplicities.
    cases = 0
    for q, h, r in product(range(2, 16), range(1, 16), range(1, 4)):
        if gcd(q, h) != 1:
            continue
        for m in range(r*(q+h) + q*h, r*(q+h) + q*h + q):
            rem = m-r*(q+h)
            v = next(j for j in range(q) if (rem-j*h) % q == 0)
            u = (rem-v*h)//q
            assert u >= 0 and (r+u)*q + (r+v)*h == m
            cases += 1
    return cases


def compatible_factors_test():
    # T cyclic. Work with valuations, avoiding radicals in the geometric mean.
    checked = 0
    for n in range(1, 12):
        a = [(i*i + 3*i + 1) % 8 for i in range(n)]
        b = [(5*i*i - 4*i + 1) % 13 for i in range(n)]
        avg = Fraction(sum(a)+sum(b),n)
        for psi in range(n):
            vals = [a[i]+b[(psi-i)%n] for i in range(n)]
            assert sum(vals) == n*avg and min(vals) <= avg
            checked += 1
    return checked


if __name__ == "__main__":
    print("four-square residue tests:", four_square_test())
    print("normalized finite character averages:", averaging_test())
    print("integer frame-length decompositions:", multiplicity_test())
    print("compatible product selections:", compatible_factors_test())
