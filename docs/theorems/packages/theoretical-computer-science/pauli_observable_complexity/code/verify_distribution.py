#!/usr/bin/env python3
"""Exact finite checks of the subgroup-radical formulas; no asymptotic backend."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
import json


def gaussian_binomial(a, b):
    if b < 0 or b > a:
        return 0
    x = Fraction(prod(2**a - 2**i for i in range(b)),
                 prod(2**b - 2**i for i in range(b)))
    assert x.denominator == 1
    return x.numerator


def symplectic_group_order(m):
    assert m >= 0
    return 2**(m*m) * prod(2**(2*j)-1 for j in range(1, m+1))


def isotropic_count(n, s):
    if s < 0 or s > n:
        return 0
    x = Fraction(prod(2**(2*n-i)-2**i for i in range(s)),
                 prod(2**s-2**i for i in range(s)))
    assert x.denominator == 1
    return x.numerator


def subtype_count(n, h, s):
    if (s < 0 or s > min(h, 2*n-h) or (h-s) % 2):
        return 0
    r = (h-s)//2
    x = Fraction(symplectic_group_order(n-s),
                 symplectic_group_order(r) * symplectic_group_order(n-s-r))
    assert x.denominator == 1
    return isotropic_count(n, s)*x.numerator


def gf2_rank(rows):
    basis = {}
    for z in rows:
        while z:
            p = z.bit_length()-1
            if p in basis:
                z ^= basis[p]
            else:
                basis[p] = z
                break
    return len(basis)


def pairing(x, y, n):
    mask = (1 << n)-1
    return (((x & mask) & (y >> n)) ^ ((y & mask) & (x >> n))).bit_count() % 2


def all_rref_subspaces(d, h):
    for pivots in combinations(range(d), h):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p+1, d) if j not in pivots]
        for choice in range(1 << len(free)):
            rows = [1 << p for p in pivots]
            for b, (i, j) in enumerate(free):
                if (choice >> b) & 1:
                    rows[i] |= 1 << j
            yield rows


def enumerated_distribution(n, h):
    counts = Counter()
    for rows in all_rref_subspaces(2*n, h):
        gram = [sum(pairing(x, y, n) << j for j, y in enumerate(rows)) for x in rows]
        counts[h-gf2_rank(gram)] += 1
    return counts


def exponent(n, k, h, r):
    s = h-2*r
    L = n+k-r-s
    if 2*L <= r:
        return Fraction(h)
    return Fraction(n+k) + Fraction(r*r, 4*L)


def main():
    report = {"description": "Exact finite verification; not a proof of imported complexity input.",
              "enumeration": [], "totals": {}}
    enumerated = 0
    for n in range(4):
        for h in range(2*n+1):
            actual = enumerated_distribution(n, h)
            expected = {s: subtype_count(n,h,s) for s in range(min(h,2*n-h)+1)
                        if subtype_count(n,h,s)}
            assert actual == expected, (n,h,actual,expected)
            assert sum(actual.values()) == gaussian_binomial(2*n,h)
            enumerated += sum(actual.values())
            report["enumeration"].append({"n":n,"h":h,"radical_counts":dict(actual)})
    distribution_cases = tail_cases = exponent_cases = 0
    for n in range(13):
        for h in range(2*n+1):
            total = gaussian_binomial(2*n,h)
            counts = {s:subtype_count(n,h,s) for s in range(min(h,2*n-h)+1)}
            assert sum(counts.values()) == total
            distribution_cases += 1
            for u in range(2*n+3):
                tail = sum(c for s,c in counts.items() if s >= u)
                assert tail * 2**(u*(u-1)//2) <= 16*total
                tail_cases += 1
            for k in range(n+3):
                rmax = h//2
                smin = h%2
                Emax = exponent(n,k,h,rmax)
                for r in range(max(0,h-n),rmax+1):
                    s = h-2*r
                    E = exponent(n,k,h,r)
                    assert 0 <= Emax-E <= Fraction(s-smin,8), (n,k,h,r,Emax,E)
                    assert E <= Fraction(9,8)*max(n+k,h)
                    if k == 0 and 3*h >= 4*n:
                        assert E == h
                    exponent_cases += 1
    report["totals"] = {"enumerated_subspaces":enumerated,
                         "exact_distribution_cases":distribution_cases,
                         "tail_inequality_cases":tail_cases,
                         "exact_exponent_cases":exponent_cases,
                         "all_assertions_passed":True}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
