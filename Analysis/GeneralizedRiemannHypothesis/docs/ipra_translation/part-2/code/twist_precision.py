"""Exact finite checks for the local twist and Selmer precision lemmas.

No nonstandard dependencies. The tuple search is over a specified small
cyclotomic field. The general upper bound is tested without enumerating it.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, floor, ceil


def order_exponent_cap(r, epsilon, s, m, costs):
    """Exponent H in the order bound ell**H. Inputs are rationals."""
    if r <= 0 or epsilon <= 0 or s < 0 or m < 1 or min(costs, default=0) < 0:
        raise ValueError("Invalid radius, cost, or dimension")
    delta = min(epsilon, F(1)) / (s + 2)
    radius = r / m
    start = 1 + ceil(1 / radius)
    blocks = 1 + floor(2 * (m * sum(costs) + 1) / delta)
    return start * (2 ** blocks)


def ordp(n, p):
    if not n:
        raise ValueError("Zero has infinite valuation")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


class Cyclotomic:
    """Integer polynomials in T=zeta-1 reduced modulo Phi_(p^h)(1+T).

    The distinct fractional parts in the T-adic power basis give the exact
    valuation normalised by v(p)=1. The caller supplies a prime p.
    """

    def __init__(self, p, h):
        self.p = p
        q = p ** (h - 1)
        self.order = p * q
        self.degree = (p - 1) * q
        self.relation = [sum(comb(i * q, j) for i in range(p) if j <= i * q)
                         for j in range(self.degree + 1)]
        assert self.relation[-1] == 1
        assert self.relation[0] % (p * p) != 0
        assert all(c % p == 0 for c in self.relation[:-1])

    def reduce(self, coeffs):
        a = list(coeffs)
        while len(a) > self.degree:
            k = len(a) - 1 - self.degree
            lead = a.pop()
            for i, c in enumerate(self.relation[:-1]):
                a[k + i] -= lead * c
        return tuple(a + [0] * (self.degree - len(a)))

    def multiply(self, a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        return self.reduce(c)

    def point(self, exponent):
        k = exponent % self.order
        return self.reduce([0] + [comb(k, i) for i in range(1, k + 1)])

    def valuation(self, a):
        return min((F(ordp(c, self.p)) + F(i, self.degree)
                    for i, c in enumerate(a) if c), default=float("inf"))

    def evaluate(self, terms, point):
        total = [0] * self.degree
        for exponents, coefficient in terms.items():
            value = self.reduce([coefficient])
            for arg, n in zip(point, exponents):
                for _ in range(n):
                    value = self.multiply(value, arg)
            total = [x + y for x, y in zip(total, value)]
        return tuple(total)


def run():
    # Swap old points for one pair of roots, common to two nonidentical
    # polynomials and powers 1,2. The example uses integer-valued old points.
    p, m, r, eps = 2, 2, F(1), F(1, 4)
    polynomials = [{(1, 0): 1, (0, 1): -1},
                   {(2, 0): 1, (1, 0): 2}]
    old_points = [(2, 0), (2, 2)]
    ring = Cyclotomic(p, 3)
    old = [ring.valuation(ring.evaluate(poly, [ring.reduce([a]) for a in oldpt]))
           for poly, oldpt in zip(polynomials, old_points)]
    H = order_exponent_cap(r, eps, 2, m, old)
    assert H >= 3

    def accepts(exponents):
        if any(ring.valuation(ring.point(k)) > r / m for k in exponents):
            return False
        for power in range(1, m + 1):
            xs = [ring.point(k * power) for k in exponents]
            for poly, cost in zip(polynomials, old):
                if ring.valuation(ring.evaluate(poly, xs)) > cost + eps:
                    return False
        return True

    ok = [k for k in product(range(ring.order), repeat=2) if accepts(k)]
    assert ok and (1, 1) not in ok and (0, 1) not in ok
    print("degree-free order-exponent cap H =", H)
    print("common tuples at order dividing 8:", len(ok), "of 64; first", ok[0])
    print("old polynomial valuations:", *old)

    checks = 0
    for e, b, t in product([1, 2, 3, 5], [F(0), F(1, 2), F(1), F(7, 3)], range(4)):
        a = 1 + floor(e * b)
        for exponents in product(range(a + 3), repeat=t):
            full = sum(exponents)
            trunc = sum(min(k, a) for k in exponents)
            assert (trunc <= floor(e * b)) == (full <= floor(e * b))
            checks += 1
    print("torsion threshold checks on finite DVR module types:", checks)


if __name__ == "__main__":
    run()
