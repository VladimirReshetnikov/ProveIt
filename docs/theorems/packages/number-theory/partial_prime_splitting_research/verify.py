#!/usr/bin/env python3
"""Finite exact checks for the overlap formulas, plus illustrative limit values.

This is not a formal proof of the asymptotic probability theorem or an audit of
its arithmetic inputs. Python 3 standard library only.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, log, isclose
from functools import reduce
from operator import mul

w = F(1, 24)
# Merge all non-I/non-D labels: their total class weight is 20/24.
weights = (1, 3, 20)

def mass(rows, test):
    return sum(weight for row, weight in rows if test(row))


def matches(row, S, marker):
    return all(row[i] == (1 if i == marker else 0)
               for i in range(len(row)) if i not in S)


def check_exact():
    checks = 0
    for r in range(3, 8):
        rows = [(row, reduce(mul, (weights[a] for a in row), 1))
                for row in product(range(3), repeat=r)]
        denom = 24 ** r
        assert sum(weight for _, weight in rows) == denom
        for marker, beta in ((None, 1), (0, 3)):
            U = [i for i in range(r) if i != marker]
            for s in range(1, min(3, len(U) - 1) + 1):
                t = r-s
                subsets = [frozenset(S) for S in combinations(U, s)]
                S = subsets[0]
                goodS = [(row, p) for row, p in rows if matches(row, S, marker)]
                single = F(sum(p for _, p in goodS), denom)
                glob = F(mass(rows, lambda row: matches(row, (), marker)), denom)
                assert single == beta*w**t
                assert glob == beta*w**r
                for T in subsets:
                    k = len(S & T)
                    joint = F(mass(goodS, lambda row: matches(row, T, marker)), denom)
                    assert joint == beta*w**(r-k)
                    # Intensity common to the two missing indicators AFTER
                    # conditioning on absence of the one global word.
                    assert joint-glob == beta*(w**(r-k)-w**r)
                    if not k:
                        assert joint-glob == 0
                    checks += 1
                for k in range(s+1):
                    exact = sum(len(S & T) == k for T in subsets)
                    expected = comb(s,k)*comb(len(U)-s,s-k)
                    assert exact == expected
                    if k:
                        upper = F(s*s, len(U)-s+1)**k
                        tail = F(sum(len(S & T) >= k for T in subsets), len(subsets))
                        assert tail <= upper
    for j in range(1, 100):
        assert 12*(j+1) <= 24**j
    print(f'Exact row-mass and intersection checks: {checks} pairs passed')
    print('Hypergeometric overlap counts, union bounds, and exponential inequality: passed')


def fine(c, x):
    return 1-exp(-c)+exp(-c)*exp(-exp(c-x))


def coarse(c, y):
    if y < 1/3:
        return 0.0
    if y < 1:
        return 1-exp(-c*y)
    return 1.0


def check_limits():
    for c in (0, .2, 1, 3, 10):
        xs = list(range(-20, 25))
        vals = [fine(c,x) for x in xs]
        assert all(0 <= z <= 1 for z in vals)
        assert all(a <= b for a,b in zip(vals,vals[1:]))
        lower, upper = 1-exp(-c/3), exp(-c)
        continuous = exp(-c/3)-exp(-c)
        assert isclose(lower+upper+continuous, 1., abs_tol=1e-14)
        assert isclose(fine(c,-20),1-exp(-c),abs_tol=1e-14)
    print('Coarse atom/density masses and fine CDF monotonicity: passed')
    print('\nIllustrative limit values (not simulation or finite-height evidence):')
    print(' c      lower atom    continuous    upper atom    fine CDF at x=0')
    for c in (0, .2, .5, 1, 2, 3):
        print(f'{c:4.1f}    {1-exp(-c/3):10.7f}    {exp(-c/3)-exp(-c):10.7f}    {exp(-c):10.7f}    {fine(c,0):10.7f}')
    print('\nFinite exact Poisson-model example for s=1 (not full coverage):')
    print(' r        c_r       all-I CDF      limiting formula at c_r')
    for r in (10, 100, 1000, 10000, 1000000):
        H = log(r)
        c = float(w)*H
        # There are r distinct omission sets. Non-global exact row classes
        # capable of satisfying them are disjoint, so this formula is exact.
        actual = 1-exp(-c)+exp(-c)*(1-exp(-(H-c)))**r
        approx = fine(c,0)
        print(f'{r:7d}  {c:10.7f}  {actual:12.9f}  {approx:12.9f}')
    print('\nCritical subsequence scales: log10(r_s) ~ c*24^s/(s*log(10)), c=1')
    for s in range(1,9):
        print(f's={s}: log10(r_s) ~ {24**s/(s*log(10)):.8g}')

if __name__ == '__main__':
    check_exact()
    check_limits()
