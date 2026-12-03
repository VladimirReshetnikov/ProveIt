#!/usr/bin/env python3
"""Finite sanity checks for the color-marker and mixed-capacity constructions.
Uses only the Python standard library. These are not a proof of the asymptotics.
"""
from itertools import combinations, product
from math import gcd, comb
from functools import reduce
import random


def sunflower(sets):
    return len({a & b for a, b in combinations(sets, 2)}) == 1


def canonical(colors):
    return len(set(colors)) in (1, len(colors))


def gcd_sunflower(nums):
    return len({gcd(a, b) for a, b in combinations(nums, 2)}) == 1


def factors(n):
    """Prime-power tokens (p,j), with j=1,...,v_p(n)."""
    out = set()
    p = 2
    while p*p <= n:
        j = 0
        while n % p == 0:
            n //= p
            j += 1
            out.add((p, j))
        p += 1
    if n > 1:
        out.add((n, 1))
    return frozenset(out)


def tag(s, w):
    return frozenset({('set', a) for a in s} | {('color', i, c) for i,c in enumerate(w)})


def good(tuples):
    return sunflower([s for s, w in tuples]) and all(canonical(c) for c in zip(*(w for s,w in tuples)))


def is_free(family, r):
    return all(not good(xs) for xs in combinations(family, r))


def mixed_product(F, G):
    return [(frozenset({(0,a) for a in s} | {(1,b) for b in t}), w+v)
            for s,w in F for t,v in G]


def primes(n):
    out=[]
    a=2
    while len(out)<n:
        if all(a%p for p in out if p*p<=a): out.append(a)
        a+=1
    return out


def private_prime_embedding(F):
    domain=sorted(set().union(*(s for s,w in F)), key=repr)
    pp=primes(len(domain)+len(F))
    base=dict(zip(domain, pp))
    from math import prod
    return [(prod(base[a] for a in s)*pp[len(domain)+i], w) for i,(s,w) in enumerate(F)]


def main():
    for r in range(3,6):
        cnt=0
        # Every equality pattern is represented by some r-tuple of values in [r].
        for w in product(range(r), repeat=r):
            assert sunflower([frozenset({c}) for c in w]) == canonical(w)
            cnt+=1
        print(f"r={r}: {cnt} single-marker tuples checked exhaustively")
    S = [factors(n) for n in range(1,41)]
    cnt=0
    for a,b in product(range(1,41), repeat=2):
        assert S[a-1]&S[b-1] == S[gcd(a,b)-1]
        cnt+=1
    print(f"Prime-power meet identity: {cnt} pairs checked")
    for r in (3,4):
        cnt=0
        for ns in combinations(range(1,41),r):
            assert gcd_sunflower(ns)==sunflower([S[n-1] for n in ns])
            cnt+=1
        print(f"r={r}: {cnt} gcd-sunflower equivalences checked")
    rng=random.Random(20261202)
    cnt=0
    for r in (3,4,5):
        for _ in range(2500):
            # Distinct pairs are allowed to have repeated set components.
            pool=[(frozenset(s),w) for s in combinations(range(5),2) for w in product(range(r),repeat=2)]
            xs=rng.sample(pool,r)
            assert good(xs)==sunflower([tag(s,w) for s,w in xs])
            cnt+=1
    print(f"Mixed tag equivalence: {cnt} seeded random tuples checked")
    # Product example: a 3-sunflower-free set family (4-cycle edges),
    # paired with all binary words of length 1, gives 8 distinct pairs.
    F=[(frozenset(s),(c,)) for s in [(0,1),(1,2),(2,3),(3,0)] for c in (0,1)]
    assert is_free(F,3)
    FF=mixed_product(F,F)
    assert len(FF)==64 and len(set(FF))==64 and is_free(FF,3)
    print(f"Mixed product: all {comb(len(FF),3)} triples checked")
    E=private_prime_embedding(FF)
    assert len({n for n,w in E})==len(FF)
    for xs in combinations(E,3):
        assert not (gcd_sunflower([n for n,w in xs]) and all(canonical(c) for c in zip(*(w for n,w in xs))))
    print(f"Private-prime embedding: all {comb(len(E),3)} triples checked; max integer={max(n for n,w in E)}")
    # Sharpness at k=1: all singleton sets, (r-1)^2 members, r-1 colors.
    for r in (3,4,5):
        A=[(frozenset({(i,j)}),(i,)) for i,j in product(range(r-1),repeat=2)]
        assert is_free(A,r)
        print(f"Rank-one canonical obstruction r={r}: {len(A)} sets checked")
    print("All finite checks passed.")

if __name__=='__main__': main()
