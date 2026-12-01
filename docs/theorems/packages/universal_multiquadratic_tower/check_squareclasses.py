#!/usr/bin/env python3
"""Finite mechanism checks, not a verification of Goldfeld, BSD, or ERH.
The small CRT witnesses intentionally do NOT satisfy the manuscript's very
large Northcott ramification bound, nor are any elliptic L-values computed.
"""
from itertools import combinations
from math import gcd, isqrt


def primes():
    n = 2
    while True:
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n
        n += 1


def squarefree(n):
    n = abs(n)
    return n != 0 and all(n % (p*p) for p in range(2, isqrt(n)+1))


def local(d, p):
    """Basis bits: p=2 (-1,5,2), odd p (nonsquare unit,p)."""
    e = 0
    while d % p == 0:
        d //= p
        e ^= 1
    if p == 2:
        return {1:0, 7:1, 5:2, 3:3}[d % 8] | (e << 2)
    return int(pow(d % p, (p-1)//2, p) == p-1) | (e << 1)


def crt(pairs):
    a, M = 0, 1
    for b, m in pairs:
        assert gcd(M, m) == 1
        a += M * (((b-a)*pow(M, -1, m)) % m)
        M *= m
    return a % M, M


def rank(xs):
    pivots = {}
    for x in xs:
        while x:
            i = x.bit_length() - 1
            if i in pivots:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return len(pivots)


def projection(d, S):
    x, pos = int(d < 0), 1
    for p in S:
        x |= local(d, p) << pos
        pos += 3 if p == 2 else 2
    return x, pos


def evaluate(mask, vectors):
    x = 0
    for i, v in enumerate(vectors):
        if mask >> i & 1:
            x ^= v
    return x


def construct_small():
    steps = [(-1, {}, [])]
    done = []
    for p in [2,3,5,7]:
        reps = [-1,5,2] if p == 2 else [next(v for v in range(2,p) if local(v,p)==1),p]
        for k,b in enumerate(reps):
            prescription = {r:1 for r in done}
            prescription[p] = b
            steps.append((1,prescription,done+[p] if k==len(reps)-1 else None))
        done.append(p)
    ds, qs, cores = [], [], []
    for n,(sign, prescription, saturated) in enumerate(steps,1):
        q = next(p for p in primes() if p > 7 and p not in prescription and all(d%p for d in ds))
        # p^2 suffices at odd p; 16 distinguishes all 2-adic classes.
        pairs = [(v % (16 if p==2 else p*p), 16 if p==2 else p*p) for p,v in prescription.items()]
        pairs.append((q,q*q))
        a,M = crt(pairs)
        a = (sign*a)%M
        d_abs = a if a else M
        while not squarefree(d_abs):
            d_abs += M
        d = sign*d_abs
        assert all(local(d,p)==local(v,p) for p,v in prescription.items())
        assert d%q==0 and d%(q*q)!=0 and all(t%q for t in ds)
        ds.append(d); qs.append(q)
        if saturated is not None:
            vecs = [projection(t,saturated)[0] for t in ds]
            width = projection(1,saturated)[1]
            assert rank(vecs)==width==n
            cores.append((n,saturated[:]))
        print(f'level={n:2d}   d={d:12d}   fresh q={q:3d}   saturated={saturated}')
    return ds, qs, cores


def test(ds, qs, cores):
    N=len(ds)
    # A fresh prime witnesses each independent square class. Earlier columns
    # have zero valuations at q_i; diagonal entries are 1, so rank is N.
    valuations = [sum((int(d%q==0)<<i) for i,q in enumerate(qs)) for d in ds]
    assert rank(valuations)==N
    for n,S in cores:
        vecs=[projection(t,S)[0] for t in ds]
        assert all(v==0 for v in vecs[n:])
        assert len({evaluate(m,vecs[:n]) for m in range(1<<n)})==1<<n
        # Find the sign-flipping class whose finite local coordinates vanish.
        flip=next(m for m in range(1<<n) if evaluate(m,vecs[:n])==1)
        assert flip!=0
        # Test non-linear deterministic local sign functions. Such functions
        # are placeholders, not computed root numbers of specific curves.
        for seed in range(7):
            def neg(mask):
                x=evaluate(mask,vecs)
                return (x&1) ^ (((x>>1)*((x>>1)+seed+3)+seed).bit_count()&1)
            assert all(neg(m^flip)==1-neg(m) for m in range(1<<N))
            for tail in range(1<<(N-n)):
                coset=[(tail<<n)|m for m in range(1<<n)]
                assert sum(neg(m) for m in coset)==1<<(n-1)
            # Arbitrary rank exceptions on the core; use 0/1 outside.
            core_ranks=[(m*7+seed)%5 for m in range(1<<n)]
            c=sum(core_ranks)-(1<<(n-1))
            for j in range(n,N+1):
                r=sum(core_ranks)+sum(neg(m) for m in range(1<<n,1<<j))
                assert r==(1<<(j-1))+c
        print(f'core {n}: full projection, later triviality, pairing, rank identity PASS')
    for n in range(1,6):
        chars=list(range(1<<n))
        for a,b in combinations(chars,2):
            assert sum((-1)**((g&(a^b)).bit_count()%2) for g in chars)==0
    print('Character table orthogonality PASS (n=1..5)')
    print('All finite checks passed. No analytic or BSD claim tested.')


if __name__=='__main__':
    test(*construct_small())
