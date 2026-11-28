#!/usr/bin/env python3
"""Exact finite-ring checks for the centered hermitian quadric bound.

Use Python 3.10+ with its standard library. R is the split quadratic algebra
or Z/(2^e)[w]/(w^2+w+1). The skew target is identified with Z/(p^e)
by multiplication by the inverse of an integral skew unit.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


class QuadraticRing:
    def __init__(self, kind, prime, exponent):
        assert kind == "split" or (kind == "unramified" and prime == 2)
        self.kind = kind
        self.p = prime
        self.e = exponent
        self.m = prime**exponent
        self.elements = list(product(range(self.m), repeat=2))

    def mul(self, x, y):
        a, b = x
        c, d = y
        if self.kind == "split":
            return a*c % self.m, b*d % self.m
        return (a*c-b*d) % self.m, (a*d+b*c-b*d) % self.m

    def star(self, x):
        a, b = x
        if self.kind == "split":
            return b, a
        return (a-b) % self.m, -b % self.m

    def trace(self, x):
        a, b = x
        return (a+b if self.kind == "split" else 2*a-b) % self.m

    def norm(self, x):
        a, b = self.mul(x, self.star(x))
        assert (a == b if self.kind == "split" else b == 0)
        return a

    def content(self, xs):
        # Ordinary positive divisors of m specify the component ideals.
        v = gcd(self.m, *(x[0] for x in xs))
        w = gcd(self.m, *(x[1] for x in xs))
        if self.kind == "split":
            return v*w, gcd(v, w)
        d = gcd(v, w)
        return d*d, d

    def ideal_zeta(self, mu):
        q = self.p if self.kind == "split" else self.p**2
        factor = sum(Fraction(1, q**(mu*j)) for j in range(self.e+1))
        return factor**(2 if self.kind == "split" else 1)

    def label(self):
        return f"{self.kind} p={self.p} e={self.e}"


def convolve(a, b, m):
    return [sum(a[j]*b[(i-j) % m] for j in range(m)) for i in range(m)]


def norm_counts(ring, subset, n):
    single = [0]*ring.m
    for y in subset:
        single[ring.norm(y)] += 1
    histogram = [1] + [0]*(ring.m-1)
    for _ in range(n):
        histogram = convolve(histogram, single, ring.m)
    return histogram


def check_ring(ring, n, multipliers):
    m, elems = ring.m, ring.elements
    h, odd = divmod(n, 2)
    size = len(elems)
    mu = h-1
    zeta = ring.ideal_zeta(mu)
    assert mu >= 1 and zeta <= 2
    neg_one = next(x for x in elems if ring.norm(x) == m-1)
    tau = next(x for x in elems if ring.trace(x) == 1)
    # Verify that the 2-by-2 integral basis used in the proof is bijective.
    def add(x, y):
        return tuple((a+b) % m for a, b in zip(x, y))
    def neg(x):
        return tuple(-a % m for a in x)
    basis_images = set()
    for x, y in product(elems, repeat=2):
        u = add(x, ring.mul(ring.star(tau), y))
        v = ring.mul(neg_one, add(x, neg(ring.mul(tau, y))))
        assert (ring.norm(u)+ring.norm(v)) % m == ring.trace(ring.mul(ring.star(x), y))
        basis_images.add((u, v))
    assert len(basis_images) == size**2

    # Independently calculate every one-coefficient linear character-free
    # pushforward, including nonunits and zero divisors.
    for x in elems:
        law = Counter(ring.trace(ring.mul(ring.star(x), y)) for y in elems)
        content_index, trace_index = ring.content([x])
        assert trace_index <= content_index
        assert law == Counter({b: size*trace_index//m for b in range(0, m, trace_index)})

    # Compare the standard form in the original orthonormal coordinates to
    # conditioning on all half-coordinates of its hyperbolic presentation.
    by_index = Counter()
    for xs in product(elems, repeat=h):
        by_index[ring.content(xs)] += 1
    conditional = [0]*m
    mean_content = Fraction(0)
    for (content_index, trace_index), multiplicity in by_index.items():
        mean_content += Fraction(content_index*multiplicity, size**h)
        weight = multiplicity*(size**h)*trace_index//m
        for b in range(0, m, trace_index):
            conditional[b] += weight
    # For both algebras Pr(trace index >= p^j) = p^(-2hj).
    # A target of valuation v receives uniform mass from indices up to p^v.
    for beta, count in enumerate(conditional):
        predicted = sum(
            (1-Fraction(1, ring.p**(2*h)))*Fraction(1, ring.p**((2*h-1)*j))
            for j in range(ring.e) if beta % ring.p**j == 0
        )
        if beta == 0:
            predicted += Fraction(1, ring.p**((2*h-1)*ring.e))
        assert predicted == Fraction(m*count, size**(2*h))
    if odd:
        conditional = convolve(conditional, norm_counts(ring, elems, 1), m)
    direct = norm_counts(ring, elems, n)
    assert conditional == direct
    density = [Fraction(m*count, size**n) for count in direct]
    assert max(density) <= mean_content <= zeta
    assert sum(density) == m

    # Scaled boxes. The input lattice has relative volume 1/D and a target
    # similarity of index D, so the density bound is zeta / D^(n-1).
    scaled = []
    for g in multipliers:
        box = {ring.mul(g, v) for v in elems}
        D = size//len(box)
        assert size == D*len(box) and gcd(m, ring.norm(g)) == D
        counts = norm_counts(ring, box, n)
        recovered = [0]*m
        for b, count in enumerate(direct):
            recovered[ring.norm(g)*b % m] += count
        assert recovered == [x*D**n for x in counts]
        max_scaled = Fraction(max(counts)*m, size**n)
        assert max_scaled*D**(n-1) <= zeta
        scaled.append((D, str(max_scaled)))
    print(f"{ring.label()}, rank {n}: {m} fibers, max density {max(density)}, "
          f"mean content {mean_content}, finite zeta {zeta}, scaled (index,max) {scaled}")
    return density, mean_content, zeta


def main():
    check_ring(QuadraticRing("unramified", 2, 2), 4, [(2, 0)])
    inert = check_ring(QuadraticRing("unramified", 2, 2), 7, [(2, 0)])
    check_ring(QuadraticRing("unramified", 2, 3), 4, [(2, 0)])
    check_ring(QuadraticRing("split", 2, 2), 6, [(2, 1), (2, 2)])
    split = check_ring(QuadraticRing("split", 3, 2), 7, [(3, 1), (1, 3), (3, 3)])
    # Independent components of a semilocal product have product laws.
    laws = [inert[0], split[0]]
    values = [prod(pair) for pair in product(*laws)]
    mean = inert[1]*split[1]
    zeta = inert[2]*split[2]
    assert sum(values) == len(values) and max(values) <= mean <= zeta <= 2
    print(f"mixed semilocal product, rank 7: {len(values)} fibers, "
          f"max density {max(values)}, mean content {mean}, finite zeta {zeta}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
