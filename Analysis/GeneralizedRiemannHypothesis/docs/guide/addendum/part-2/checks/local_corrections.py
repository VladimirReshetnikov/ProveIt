#!/usr/bin/env python3
"""Exact finite checks for the orbit, restricted-index, and projection formulas.

All tests are independent of Lean and use only the standard Python library.
The examples check formulas for specified small matrices, not the existence
or arithmetic properties of the geometric period maps.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from random import Random


def inverse(matrix):
    """Invert a square matrix over Q, returning None at a singular intersection."""
    size = len(matrix)
    rows = [
        list(map(Fraction, row)) + [Fraction(i == j) for j in range(size)]
        for i, row in enumerate(matrix)
    ]
    for j in range(size):
        pivot = next((i for i in range(j, size) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [a / rows[j][j] for a in rows[j]]
        for i in range(size):
            if i != j:
                c = rows[i][j]
                rows[i] = [a - c * b for a, b in zip(rows[i], rows[j])]
    return [row[size:] for row in rows]


@lru_cache(maxsize=None)
def vertex_systems(p, r, displacements):
    """List all choices of positive variables and a square set of tight rows."""
    # Column (s,l) consumes p**l at s and 1 at s+l.
    cols = [
        [p**l * (i == s) + (i == (s + l) % r) for i in range(r)]
        for s in range(r) for l in displacements
    ]
    systems = []
    for k in range(1, r + 1):
        for support in combinations(cols, k):
            for tight in combinations(range(r), k):
                square = [[col[i] for col in support] for i in tight]
                inv = inverse(square)
                if inv is not None:
                    systems.append((support, tight, inv))
    return systems


def vertex_maximum(p, data, displacements):
    """Enumerate rational vertices of a bounded packing polytope."""
    best = Fraction(0)
    for support, tight, inv in vertex_systems(p, len(data), displacements):
        y = [sum(a * data[i] for a, i in zip(row, tight)) for row in inv]
        if min(y) < 0:
            continue
        if all(sum(col[i] * v for col, v in zip(support, y)) <= cap
               for i, cap in enumerate(data)):
            best = max(best, sum(y))
    return best


def check_orbits():
    cases = [(p, d) for p in (2, 3, 5) for d in product(range(6), repeat=2)]
    cases += [(3, (1, 10)), (3, (10, 1)), (3, (4, 4))]
    for p in (2, 3):
        for d in [(0, 0, 0), (1, 2, 3), (7, 2, 1),
                  (1, 1, 1, 1), (1, 0, 0, 1), (8, 1, 5, 2), (3, 1, 9, 0)]:
            cases.extend((p, d[j:] + d[:j]) for j in range(len(d)))

    maxima = {}
    for p, data in cases:
        if (p, data) in maxima:
            continue
        r = len(data)
        opt = vertex_maximum(p, data, tuple(range(1, r, 2)))
        maxima[p, data] = opt
        total = sum(data)
        correction = Fraction(p * total, p*p-1) - opt
        assert Fraction(total, p*p-1) <= correction <= Fraction(p*total, p*p-1)
        cyclic = [
            Fraction(sum((-1)**a * p**(r-1-a) * data[(s-a) % r] for a in range(r)),
                     p**r - (-1)**r) for s in range(r)
        ]
        assert all(p * cyclic[s] + cyclic[s-1] == cap for s, cap in enumerate(data))
        assert (opt == Fraction(total, p+1)) == (min(cyclic) >= 0)
        if r == 2:
            assert opt == min(*data, Fraction(total, p+1))
    for (p, data), opt in maxima.items():
        rotated = data[1:] + data[:1]
        assert opt == maxima[p, rotated]
    assert maxima[3, (1, 10)] == 1 and maxima[3, (4, 4)] == 2
    # On this orbit a positive displacement 3 strictly improves the optimum.
    assert maxima[2, (1, 0, 0, 1)] > vertex_maximum(2, (1, 0, 0, 1), (1,))
    return len(maxima)


def exponent(n, p):
    assert n > 0
    a = 0
    while n % p == 0:
        a += 1
        n //= p
    return a


def exact_log(n, p):
    a = exponent(n, p)
    assert n == p**a
    return a


def minors_value(columns, p):
    dets = [abs(a*d-b*c) for (a, b), (c, d) in combinations(columns, 2)]
    return min(exponent(n, p) for n in dets if n)


def add_generators(subgroup, columns, modulus):
    """Generate an actual subgroup of (Z/modulus)^2 by enumerating cosets."""
    group = set(subgroup)
    for a, b in columns:
        if (a % modulus, b % modulus) in group:
            continue
        base = tuple(group)
        x, y = a % modulus, b % modulus
        while (x, y) not in group:
            group.update(((u + x) % modulus, (v + y) % modulus) for u, v in base)
            x, y = (x+a) % modulus, (y+b) % modulus
    return group


def scale(columns, factor):
    return [(a * factor, b * factor) for a, b in columns]


def check_indices():
    rng = Random(1903)
    count = layers = 0
    axes = [(1, 0), (0, 1)]
    for p, n in [(2, 3), (3, 3), (3, 5)]:
        modulus = p**n
        level = scale(axes, modulus)
        matrices = [level + [(modulus, 0), (0,p)], level + [(1, p), (p*p, 0)]]
        if n <= 3:
            for _ in range(9):
                extra = [(rng.randrange(modulus), rng.randrange(modulus)) for _ in range(3)]
                matrices.append(level + extra)
        for cols in matrices:
            h = add_generators({(0, 0)}, cols, modulus)
            c = minors_value(cols, p)
            assert c == exact_log(modulus**2 // len(h), p)
            a1 = min(exponent(abs(x), p) for col in cols for x in col if x)
            a2 = c - a1
            assert a2 >= a1
            for t in range(n+1):
                num = add_generators(h, scale(axes, p**t), modulus)
                den = add_generators(h, scale(axes, p**(t+1)), modulus)
                observed_generators = exact_log(len(num) // len(den), p)
                assert observed_generators == sum(a > t for a in [a1, a2])
                layers += 1
            for basis in [[], [(1,1)], [(0,1)], [(1,p)], [(p,1)], axes]:
                full = add_generators({(0, 0)}, basis, modulus)
                for depth in range(min(n, 2)+1):
                    pk = scale(basis, p**depth)
                    at_depth = add_generators({(0, 0)}, pk, modulus)
                    actual = exact_log(len(full) // len(at_depth & h), p)
                    predicted = depth * len(basis) + c - minors_value(cols + pk, p)
                    assert actual == predicted
                    if n == 5 and cols == matrices[0] and depth == 1:
                        if basis == [(1,1)]:
                            assert actual == 5
                        if basis == [(0,1)]:
                            assert actual == 1
                    count += 1
    return count, layers


def check_ramification():
    """Use a genuine e=2 example over Z[sqrt(2)]/((sqrt(2))**4)."""
    # The residue field is F_2; modulo pi**4=4 a ring element is
    # a+b*pi with both coefficients in Z/4 and pi**2=2=p.
    ring = list(product(range(4), repeat=2))
    pi = (0, 1)
    unit = (1, 0)
    zero = (0, 0)

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c + 2*b*d) % 4, (a*d + b*c) % 4

    def add(x, y):
        return (x[0]+y[0]) % 4, (x[1]+y[1]) % 4

    def power(k):
        x = unit
        for _ in range(k):
            x = mul(x, pi)
        return x

    def gen(columns):
        values = {(zero, zero)}
        for x, y in columns:
            values = {(add(u, mul(c,x)), add(v, mul(c,y)))
                      for u, v in values for c in ring}
        return values

    def shift(lattice, k):
        return {(mul(power(k), u), mul(power(k), v)) for u, v in lattice}

    ambient = set(product(ring, repeat=2))
    cols = [(power(3), zero), (zero, pi)]
    h = gen(cols)
    count = 0
    for v1, v2, val1, val2 in [
        (unit, unit, 0, 0), (unit, pi, 0, 1),
        (zero, unit, 100, 0), (pi, unit, 1, 0)
    ]:
        lattice = gen([(v1,v2)])
        for k0 in (0, 1, 2):
            actual = exact_log(len(lattice) // len(h & shift(lattice, 2*k0)), 2)
            # Determinants after adjoining p**k0*v have the three valuations
            # of diag(pi**3, pi) and the two mixed minors.
            augmented = min(4, 3 + 2*k0 + val2, 1 + 2*k0 + val1)
            assert actual == 2*k0 + 4 - augmented
            count += 1
    for depth in (0, 1, 2):
        total = {(add(a,c),add(b,d)) for a,b in h for c,d in shift(ambient,2*depth)}
        next_level = {(add(a,c),add(b,d)) for a,b in h
                      for c,d in shift(ambient,2*depth+1)}
        assert exact_log(len(total)//len(next_level), 2) == sum(a > 2*depth for a in [3,1])
        count += 1
    return count


def check_projections():
    """Compare the minors formula to denominators of rational projection of Z^2."""
    rng = Random(583)
    count = 0
    for p in [2, 3, 5]:
        for _ in range(60):
            a, b, c, d = [rng.randrange(-6,7) for _ in range(4)]
            if a*d-b*c == 0:
                continue
            # Columns may themselves be imprimitive at the prime under test.
            left, right = rng.randrange(3), rng.randrange(3)
            A = (a*p**left, b*p**left)
            B = (c*p**right, d*p**right)
            vA = exponent(gcd(*A), p)
            vB = exponent(gcd(*B), p)
            vdet = exponent(abs(A[0]*B[1]-A[1]*B[0]), p)
            # Project the two standard basis vectors along B onto the first line.
            coeffs = [Fraction(B[1], A[0]*B[1]-A[1]*B[0]),
                      Fraction(-B[0], A[0]*B[1]-A[1]*B[0])]
            denominators = [abs((u*x).denominator) for u in coeffs for x in A]
            actual = max(exponent(t, p) for t in denominators)
            assert actual == vdet-vA-vB
            count += 1
    return count


if __name__ == '__main__':
    print(f'Orbit LP instances, by exact vertex enumeration: {check_orbits()}')
    indices, layers = check_indices()
    print(f'Restricted lengths, by finite subgroup intersections: {indices}')
    print(f'Generator counts, by finite successive quotients: {layers}')
    print(f'Ramified quadratic DVR, finite length and layer checks: {check_ramification()}')
    print(f'Projection lengths, by rational projector denominators: {check_projections()}')
