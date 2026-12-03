#!/usr/bin/env python3
"""Finite regression checks; no computational assumption in the proofs.
Python 3 standard library only. Run: python3 verify.py
"""
from itertools import combinations, product
from functools import lru_cache
from math import gcd
import random


def layers(n):
    s = set()
    p = 2
    while p*p <= n:
        j = 0
        while n % p == 0:
            n //= p
            j += 1
            s.add((0, p, j))
        p += 1
    if n > 1:
        s.add((0, n, 1))
    return frozenset(s)


def sunflower(sets):
    intersections = [a & b for a, b in combinations(sets, 2)]
    return len(set(intersections)) == 1


def canonical(values):
    return len(set(values)) in (1, len(values))


def augment(S, word):
    return S | frozenset((1, i, x) for i, x in enumerate(word))


def gcd_sunflower(nums):
    return len({gcd(a,b) for a,b in combinations(nums,2)}) == 1


def check_tag_identity():
    rng = random.Random(20261202)
    checks = 0
    for r in (3,4,5):
        for nums in combinations(range(1, 15), r):
            S = [layers(n) for n in nums]
            assert sunflower(S) == gcd_sunflower(nums)
            for t in (0,1,3):
                words = [tuple(rng.randrange(r+1) for _ in range(t)) for _ in nums]
                A = [augment(s,w) for s,w in zip(S,words)]
                good = gcd_sunflower(nums) and all(canonical(col) for col in zip(*words))
                assert sunflower(A) == good
                checks += 1
    print(f'Tag identity: {checks} deterministic sampled label assignments, passed.')


def check_private_primes():
    # Repeated physical sets are allowed in decorated capacity; private primes
    # realize them as distinct integers without changing pairwise GCDs.
    S = [frozenset((0,p,1) for p in s) for s in [(2,3),(2,3),(2,5),(3,5),(2,5)]]
    W = [(0,0),(0,1),(1,0),(1,1),(2,0)]
    priv = [7,11,13,17,19]
    nums = [q*__import__('math').prod(x[1] for x in s) for s,q in zip(S,priv)]
    assert len(set(nums)) == len(nums)
    for r in (3,4,5):
        for I in combinations(range(len(nums)),r):
            assert gcd_sunflower([nums[i] for i in I]) == sunflower([S[i] for i in I])
            assert sunflower([augment(S[i],W[i]) for i in I]) == (gcd_sunflower([nums[i] for i in I]) and all(canonical(col) for col in zip(*(W[i] for i in I))))
    print('Private-prime realization with repeated supports: passed.')


@lru_cache(None)
def partitions(n):
    """All restricted-growth words representing set partitions of [n]."""
    if n == 0: return ((),)
    return tuple(w+(i,) for w in partitions(n-1) for i in range(max(w, default=-1)+2))


@lru_cache(None)
def noncanonical_masks(n, edges):
    # A bit is 1 exactly if this partition kills that GCD triple.
    out = set()
    full = (1 << len(edges)) - 1
    for w in partitions(n):
        mask = 0
        for j,(a,b,c) in enumerate(edges):
            if len({w[a],w[b],w[c]}) == 2:
                mask |= 1 << j
        if mask == full:
            return (full,)
        out.add(mask)
    return tuple(out)


def feasible(nums, t):
    edges = tuple(I for I in combinations(range(len(nums)),3) if gcd_sunflower([nums[i] for i in I]))
    if not edges: return True
    if t == 0: return False
    full = (1 << len(edges))-1
    masks = noncanonical_masks(len(nums),edges)
    if full in masks: return True
    if t == 1: return False
    # Search two partitions by their masks. Exact, without assuming binary labels.
    return any(a|b == full for a,b in combinations(masks,2))


def extremal(N,t):
    for m in range(N,-1,-1):
        for nums in combinations(range(1,N+1),m):
            if feasible(nums,t): return m,nums
    raise AssertionError


def main():
    check_tag_identity()
    check_private_primes()
    print('Exact small N values, r=3. F_t = maximum with t simultaneous colorings.')
    print('N  F_0  F_1  F_2  witness for F_1')
    for N in range(1,10):
        a,b,c = [extremal(N,t) for t in range(3)]
        assert a[0] <= b[0] <= c[0] <= N
        print(f'{N:2d} {a[0]:4d} {b[0]:4d} {c[0]:4d}  {b[1]}')
    print('All checks passed. These finite checks do not establish asymptotics.')

if __name__ == '__main__':
    main()
