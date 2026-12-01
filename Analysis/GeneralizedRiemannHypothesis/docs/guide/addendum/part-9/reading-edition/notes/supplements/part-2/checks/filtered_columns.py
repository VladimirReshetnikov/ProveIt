#!/usr/bin/env python3
"""Finite rational tests of the filtered-column and imprimitive-character arguments."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random


def rank(columns):
    """Exact rank from echelon vectors indexed by their leading coordinate."""
    pivots = {}
    for column in columns:
        v = list(map(Fraction, column))
        for j in range(len(v)):
            multiplier = v[j]
            if not multiplier:
                continue
            if j not in pivots:
                pivots[j] = [entry / multiplier for entry in v]
                break
            v = [a - multiplier * b for a, b in zip(v, pivots[j])]
    return len(pivots)


def jacobi(n, m):
    n %= m
    sign = 1
    while n:
        while n % 2 == 0:
            n //= 2
            if m % 8 in (3, 5):
                sign *= -1
        if n % 4 == m % 4 == 3:
            sign *= -1
        n, m = m % n, n
    return sign if m == 1 else 0


def check_greedy():
    rng = Random(7907)
    count = 0
    for _ in range(180):
        weights = [rng.randrange(-2, 6) for _ in range(7)]
        slopes = sorted((rng.randrange(-2, 6) for _ in range(3)), reverse=True)
        cols = [
            [rng.randint(-2, 2) if slope >= w else 0 for slope in slopes]
            for w in weights
        ]
        chosen = []
        for i in sorted(range(len(cols)), key=weights.__getitem__, reverse=True):
            trial = chosen + [i]
            if rank([cols[j] for j in trial]) == len(trial):
                chosen = trial
        k = len(chosen)
        assert k == rank(cols)
        assert all(weights[i] <= slope for i, slope in zip(chosen, slopes))
        brute = max(sum(weights[i] for i in inds)
                    for inds in combinations(range(len(cols)), k)
                    if rank([cols[i] for i in inds]) == k)
        assert brute == sum(weights[i] for i in chosen)
        count += 1
    return count


def check_character_sieve():
    count = 0
    for c in (3, 5, 7, 15, 21, 33, 35):
        for primes in ((), (3,), (5,), (3, 5), (3, 7), (2, 3, 5)):
            r = 1
            for p in primes:
                r *= p
            for x in (0, 1, 7, 31, 80):
                direct = sum(jacobi(n, c) for n in range(1, x + 1) if gcd(n, r) == 1)
                sieve = 0
                for flags in product((False, True), repeat=len(primes)):
                    d = 1
                    for flag, p in zip(flags, primes):
                        if flag:
                            d *= p
                    inner = sum(jacobi(n, c) for n in range(1, x // d + 1))
                    sieve += (-1) ** sum(flags) * jacobi(d, c) * inner
                assert sieve == direct
                count += 1
    return count


if __name__ == "__main__":
    print(f"Filtered-column tests against exhaustive bases: {check_greedy()}")
    print(f"Imprimitive partial sums against the Mobius sieve: {check_character_sieve()}")
