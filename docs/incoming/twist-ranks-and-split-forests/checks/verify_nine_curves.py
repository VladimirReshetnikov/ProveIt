#!/usr/bin/env python3
"""Construct and verify the squarefree-twist rank laws for the 3x3 example.

The curve indexed by (T,t) is the quadratic twist by t of the curve
y^2+xy=x^3-36*T/(1-1728*T)*x-T/(1-1728*T).
Prime-local rules are the tame Kodaira root numbers supplied in the paper.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def factor(n):
    n = abs(n)
    factors = {}
    candidate = 2
    while candidate * candidate <= n:
        while n % candidate == 0:
            factors[candidate] = factors.get(candidate, 0) + 1
            n //= candidate
        candidate += 1 if candidate == 2 else 2
    if n > 1:
        factors[n] = 1
    return factors


def legendre(a, p):
    u = pow(a % p, (p - 1) // 2, p)
    return -1 if u == p - 1 else u


def make_curve(markers, bit):
    T = prod(markers)
    K = 1728 * T - 1
    support = factor(K)
    assert all(e == 1 for e in support.values()) and K % 8 == 7
    base_sign = -((-1) ** len(markers)) * prod(legendre(-2, p) for p in support)
    assert base_sign == (-1) ** len(markers)
    twist = -131
    assert T * K % 131 and all(legendre(twist, p) == 1 for p in markers)
    sign = -base_sign
    conductor = twist ** 2 * T * K ** 2
    assert sign == (-1) ** bit
    assert prod(p for p, e in factor(conductor).items() if e % 2) == T
    return T, twist, base_sign, sign, conductor


def full_rank_density(rows):
    # Independent mod-p data for a positive squarefree integer. At each p:
    # two unramified signs each have mass p/(2(p+1)), ramification 1/(p+1).
    markers = {p for group, _ in rows for p in group}
    bad = [set(factor(1728 * prod(group) - 1)) for group, _ in rows]
    primes = markers | {p for factors in bad for p in factors if p % 4 == 3}
    offset = sum(bit << i for i, (_, bit) in enumerate(rows))
    law = {offset: 1}
    for p in sorted(primes):
        marker = sum((p in group) << i for i, (group, _) in enumerate(rows))
        discrepancy = sum((p % 4 == 3 and p in factors) << i for i, factors in enumerate(bad))
        updated = Counter()
        for word, mass in law.items():
            updated[word] += p * mass
            updated[word ^ marker] += p * mass
            updated[word ^ marker ^ discrepancy] += 2 * mass
        law = updated
    diagonal = (1 << 0) | (1 << 4) | (1 << 8)
    numerator = sum(mass for word, mass in law.items()
                    if word.bit_count() + (word & diagonal).bit_count() == 3)
    return Fraction(numerator, sum(law.values()))


def main():
    p, q, r, s = 5, 7, 11, 13
    # Order (1,1),(1,2),(1,3), (2,1),... . Last row/column complete odd parity.
    rows = [((p,), 0), ((q,), 0), ((p, q), 1),
            ((r,), 0), ((s,), 0), ((r, s), 1),
            ((p, r), 1), ((q, s), 1), ((p, q, r, s), 1)]
    print('row,col   T     t    sign before/after    final conductor')
    for index, (markers, bit) in enumerate(rows):
        T, twist, old, sign, conductor = make_curve(markers, bit)
        print(f'{index//3+1},{index%3+1} {T:8} {twist:5} {old:+3}/{sign:+d}  {conductor}')
    distribution = Counter()
    cycle_matchings = 0
    for word in product((0, 1), repeat=4):
        bits = dict(zip((p, q, r, s), word))
        ranks = [int((b + sum(bits[t] for t in markers)) % 2) for markers, b in rows]
        assert all(sum(ranks[i::3]) % 2 == 1 for i in range(3))
        assert all(sum(ranks[i:i+3]) % 2 == 1 for i in range(0, 9, 3))
        distribution[sum(ranks)] += 1
        cycle_matchings += sum(ranks) + ranks[0] + ranks[4] + ranks[8] == 3
    assert distribution == {3: 6, 5: 9, 9: 1}
    assert cycle_matchings == 2
    print('rank-word counts', dict(sorted(distribution.items())))
    print('K3,3 with its diagonal removed: 2/16 gives coprime density 1/8')
    density = full_rank_density(rows)
    assert density == Fraction(7129432042037447235266083, 85570034828744622782545920)
    print('All positive squarefree twists:', density, 'approx.', float(density))


if __name__ == '__main__':
    main()
