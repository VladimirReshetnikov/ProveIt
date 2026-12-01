#!/usr/bin/env python3
"""Exact digit-count verification and certified dimension intervals.

No third-party packages. Every count and interval endpoint is rational/integer.
This tests the finite combinatorics only; the dimension interpretation depends
on Proposition 5.1 of the accompanying manuscript and its imported theorem.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import csv
import math
import random

SCALE = 10**25
TERMS = 32


def series(z):
    """Bounds on log((1+z)/(1-z)) for 0<=z<=1/3."""
    assert 0 <= z <= F(1, 3)
    z2 = z*z
    power = z
    s = F(0)
    for k in range(TERMS):
        s += 2*power/(2*k+1)
        power *= z2
    return s, s + 2*power/((2*TERMS+1)*(1-z2))


L2, U2 = series(F(1, 3))


def floor_scaled(x, scale=SCALE):
    return x.numerator*scale//x.denominator


def ceil_scaled(x, scale=SCALE):
    return -floor_scaled(-x, scale)


@lru_cache(maxsize=None)
def ilog(k):
    """Scaled integer bounds on log(k) from a positive-term series."""
    assert k >= 1
    e = k.bit_length()-1
    base = 1 << e
    lo, hi = series(F(k-base, k+base))
    return floor_scaled(e*L2 + lo), ceil_scaled(e*U2 + hi)


def digit_mask(m, a):
    counts = Counter({0: 1})
    for x in a:
        updated = Counter()
        for z, c in counts.items():
            for j in range(m):
                updated[z + x*j] += c
        counts = updated
    return counts


def distribution(b, m, a, n):
    w = digit_mask(m, a)
    counts = Counter({0: 1})
    for _ in range(n):
        updated = Counter()
        for z, c in counts.items():
            for s, v in w.items():
                updated[b*z+s] += c*v
        counts = updated
    assert sum(counts.values()) == m**(len(a)*n)
    return counts


def brute(b, m, a, n):
    digits = [sum(x*b**(n-1-j) for j,x in enumerate(w))
              for w in product(range(m), repeat=n)]
    return Counter(sum(x*z for x,z in zip(a, zs))
                   for zs in product(digits, repeat=len(a)))


def entropy_bounds(counts):
    total = sum(counts.values())
    lo, hi = ilog(total)
    low, high = total*lo, total*hi
    for c, multiplicity in Counter(counts.values()).items():
        l, u = ilog(c)
        low -= multiplicity*c*u
        high -= multiplicity*c*l
    return max(F(0), F(low, total*SCALE)), F(high, total*SCALE)


def carry_bound(b, m, a):
    return 2 + ((m-1)*sum(map(abs,a)))//(b-1)


def dimension_bounds(b,m,a,n,counts=None):
    assert b>=3 and m*m>b and 1<m<b and math.gcd(b,m)==1
    assert any(a) and n>=1
    if counts is None:
        counts = distribution(b,m,a,n)
    h_lo,h_hi = entropy_bounds(counts)
    _, logk_hi = ilog(carry_bound(b,m,a))
    logb_lo, logb_hi = ilog(b)
    low = max(F(0),(h_lo-F(logk_hi,SCALE))/F(n*logb_hi,SCALE))
    high = min(F(1),h_hi/F(n*logb_lo,SCALE))
    assert low<=high
    return low,high


def outward(x, up=False, places=10):
    v = (ceil_scaled if up else floor_scaled)(x,10**places)
    assert v >= 0
    return f'{v//10**places}.{v%10**places:0{places}d}'


def main():
    rng=random.Random(148)
    trials=0
    for b,m in [(3,2),(5,3),(7,3),(8,3),(8,5)]:
        for _ in range(12):
            d=rng.choice([2,3]); a=tuple(rng.randint(-4,4) for _ in range(d))
            if not any(a): continue
            n=rng.choice([1,2]); k=rng.choice([1,2]);
            cn=distribution(b,m,a,n); ck=distribution(b,m,a,k)
            assert cn==brute(b,m,a,n) and ck==brute(b,m,a,k)
            merged=Counter(); fibers=defaultdict(int)
            for u,cu in cn.items():
                for v,cv in ck.items():
                    z=b**k*u+v
                    merged[z]+=cu*cv
                    fibers[z]+=1
            assert merged==distribution(b,m,a,n+k)
            assert max(fibers.values())<=carry_bound(b,m,a)
            trials+=1
    print(f'PASS: {trials} deterministic finite cases: exact convolution, independent enumeration, and carry-fiber bound.')
    print(f'Certified logarithm arithmetic: {TERMS} terms, rational geometric tail, outward grid 10^-25.')
    cases=[(3,2,(1,0),10),(3,2,(1,1),10),(3,2,(1,-1),10),
           (3,2,(1,2),9),(3,2,(1,3),9),(3,2,(1,7),8),
           (5,3,(1,1),7),(5,3,(1,2),7),(3,2,(1,1,1),9),
           (3,2,(1,2,4),8)]
    rows=[]
    for b,m,a,n in cases:
        counts=distribution(b,m,a,n)
        lo,hi=dimension_bounds(b,m,a,n,counts)
        # Independent check of exact simple cases using entropy log identities.
        if b==3 and m==2 and a in [(1,0),(1,1),(1,-1)]:
            xlo,xhi=ilog(2); ylo,yhi=ilog(3)
            factor=F(1) if a==(1,0) else F(3,2)
            exactlo=factor*F(xlo,yhi); exacthi=factor*F(xhi,ylo)
            assert lo<=exacthi and exactlo<=hi
        r=dict(base=b,digits=m,vector=':'.join(map(str,a)),n=n,
               support=len(counts),carry_bound=carry_bound(b,m,a),
               dimension_lower=outward(lo),dimension_upper=outward(hi,up=True))
        rows.append(r)
        print(f'b={b}, m={m}, a={a}, n={n}: [{r["dimension_lower"]}, {r["dimension_upper"]}] (support {len(counts)})')
    out=Path(__file__).with_name('entropy_examples.csv')
    with out.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0].keys()); writer.writeheader();writer.writerows(rows)
    print('PASS: certified sample intervals and consistency with known axis/diagonal values.')
    print('Scope: finite computation only; no claim of an independent formal verification of the infinite theorems.')


if __name__=='__main__':
    main()
