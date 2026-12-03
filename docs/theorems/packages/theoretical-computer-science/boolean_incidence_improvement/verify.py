#!/usr/bin/env python3
"""Exact integer certificates for the endpoint-threshold spectral bound.
No floating point is used for any inequality.  Run with Python 3.10+.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
import csv
import json
from pathlib import Path

SCALE = 10**14
GRID = 2**18                     # all box endpoints are integers / GRID
TARGET = Q(17491, 5000)           # strict upper bound on the envelope
FAMILIES = ((9, 1), (10, 1), (11, 1), (12, 1), (13, 2), (12, 2))


def ceildiv(a, b):
    return -(-a // b)


def ceilq(x):
    return ceildiv(x.numerator, x.denominator)


@lru_cache(None)
def ln_upper(m):
    """Integer L with ln(m) <= L/SCALE, by a geometric atanh tail."""
    assert m >= 1
    if m == 1:
        return 0
    def log_bound(z):
        y = (z-1)/(z+1)
        assert 0 <= y <= Q(1,3)
        M = 24
        return 2*sum(y**(2*j+1)/ (2*j+1) for j in range(M)) + 2*y**(2*M+1)/((2*M+1)*(1-y*y))
    k = m.bit_length()-1
    return ceilq(SCALE*(k*log_bound(Q(2))+log_bound(Q(m, 2**k))))


@lru_cache(maxsize=200000)
def exp_upper(x):
    """Integer E with exp(x/SCALE) <= E/SCALE. All rounding upward."""
    assert 0 <= x <= 30*SCALE
    if x == 0:
        return SCALE
    term = total = SCALE
    for j in range(1, 61):
        term = ceildiv(term*x, SCALE*j)
        total += term
    # Beyond term 61, the successive ratios are <= 30/62 < 1/2.
    return total + 2*ceildiv(term*x, SCALE*61)


def pow2_upper(e):
    return exp_upper(ceildiv(e*ln_upper(2), SCALE))


def product_power_upper(m, p, n, q):
    return exp_upper(ceildiv(p*ln_upper(m)+q*ln_upper(n), SCALE))


def sqrt_scaled_upper(num, den):
    # upper bound on SCALE*sqrt(num/den)
    a = num*SCALE*SCALE
    v = isqrt(a//den)
    return v + (v*v*den < a)


@lru_cache(None)
def coefficients(k,h):
    # number of endpoint boxes with d free middle coordinates
    b = [comb(k,d)*sum(comb(k-d,s) for s in range(k-d+1)
                       if s <= h or k-d-s <= h) for d in range(k+1)]
    # middle boxes: multiplicity, number of allowed S, number of allowed U
    a = []
    for j in range(k+1):
        m = sum(comb(j,s) for s in range(h+1,j+1))
        n = sum(comb(k-j,s) for s in range(h+1,k-j+1))
        if m and n:
            a.append((comb(k,j),m,n))
    assert sum(b[d]*2**d for d in range(k+1))+sum(c*m*n for c,m,n in a)==4**k
    return b,a


@lru_cache(None)
def middle_upper(k,h,r):
    # r is scaled upper bound
    b,_ = coefficients(k,h)
    return sum(c*pow2_upper(r*d) for d,c in enumerate(b) if c)


def candidate_bound(k,h,p,q,r):
    _,a = coefficients(k,h)
    return middle_upper(k,h,r)+sum(c*product_power_upper(m,p,n,q) for c,m,n in a)


def less(bound,k):
    return bound*TARGET.denominator**k < SCALE*TARGET.numerator**k


def certify_box(rl,rh,ul,uh):
    # s=p+q <= 1+sqrt((1-r)*(1-r*u^2)); d=|p-q|=r*u.
    # Bound s and d independently, then use paired symmetry.
    r = ceildiv(SCALE*rh,GRID)
    bound=2*SCALE+pow2_upper(r)
    if less(bound,1):
        return 'endpoint',bound,1
    # A <= 2+2^sqrt(1-r) from p,q<=1, p+q<=1+sqrt(1-r).
    bound=2*SCALE+pow2_upper(sqrt_scaled_upper(GRID-rl,GRID))
    if less(bound,1):
        return 'middle-coarse',bound,1
    su = SCALE+sqrt_scaled_upper((GRID-rl)*(GRID**3-rl*ul**2), GRID**4)
    du = ceildiv(SCALE*rh*uh,GRID**2)
    p,q=ceildiv(su+du,2),ceildiv(su-du,2)
    bound=pow2_upper(p)+pow2_upper(q)
    if less(bound,1):
        return 'middle',bound,1
    for k,h in FAMILIES:
        bound=candidate_bound(k,h,p,q,r)
        if less(bound,k):
            return f'block-{k}-{h}',bound,k
    return None


def verify_cover(write_csv=False):
    stack=[(0,GRID,0,GRID,0)]
    counts=Counter(); maxdepth=0; visited=0; leaves=[]
    while stack:
        rl,rh,ul,uh,depth=stack.pop()
        visited+=1
        result=certify_box(rl,rh,ul,uh)
        if result:
            method,bound,k=result
            counts[method]+=1; maxdepth=max(maxdepth,depth)
            leaves.append((rl,rh,ul,uh,depth,method,bound,k))
            continue
        # Split the longest dimension; allow a dyadic grid of resolution 2^-18.
        if rh-rl >= uh-ul and rh-rl > 1:
            mid=(rl+rh)//2
            stack.extend([(rl,mid,ul,uh,depth+1),(mid,rh,ul,uh,depth+1)])
        elif uh-ul > 1:
            mid=(ul+uh)//2
            stack.extend([(rl,rh,ul,mid,depth+1),(rl,rh,mid,uh,depth+1)])
        else:
            raise AssertionError(('uncertified',rl,rh,ul,uh))
    assert visited == 2*sum(counts.values())-1
    assert sum((rh-rl)*(uh-ul) for rl,rh,ul,uh,*_ in leaves)==GRID**2
    if write_csv:
        with Path(__file__).with_name("spectral_cover.csv").open("w",newline="") as f:
            w=csv.writer(f); w.writerow(("r_lower","r_upper","u_lower","u_upper","depth","method","scaled_upper_bound","power")); w.writerows(leaves)
    return dict(target=str(TARGET), leaves=dict(sorted(counts.items())),
                max_depth=maxdepth, visited=visited)


def subsets(v):
    t=v
    while True:
        yield t
        if not t: break
        t=(t-1)&v


def boxes(k,h):
    full=(1<<k)-1
    for a in range(full+1):
        for c in subsets(full^a):
            if a.bit_count() <= h or c.bit_count() <= h:
                # a=S, c=complement U, free middle in [S,U]
                U=full^c
                yield ((a,),tuple(a|t for t in subsets(U^a)),(U,))
    for b in range(full+1):
        ss=tuple(a for a in subsets(b) if a.bit_count()>h)
        us=tuple(full^c for c in subsets(full^b) if c.bit_count()>h)
        if ss and us:
            yield (ss,(b,),us)


def check_partitions():
    # Verify disjoint exhaustive support and shape ledger for every block used.
    cases=[]
    for k,h in ((2,0),(3,0),(4,0),(5,1),*FAMILIES):
        seen=bytearray(4**k)
        # Each coordinate is uniquely encoded by 0=000,1=001,2=011,3=111.
        # Precompute spreading masks to avoid an inner loop over k bits.
        spread=[0]*(1<<k)
        for i in range(1,1<<k):
            bit=i&-i
            spread[i]=spread[i^bit]+(1<<(2*(bit.bit_length()-1)))
        ledger=Counter(); nbox=0
        for ss,ts,us in boxes(k,h):
            nbox+=1; ledger[(len(ss),len(ts),len(us))]+=1
            for a,b,c in product(ss,ts,us):
                assert a&b==a and b&c==b
                code=spread[a]+spread[b]+spread[c]
                assert seen[code]==0
                seen[code]=1
        assert all(seen)
        b,a=coefficients(k,h)
        expected=Counter({(1,2**d,1):c for d,c in enumerate(b) if c})
        for c,m,n in a: expected[(m,1,n)]+=c
        assert ledger==expected
        cases.append(dict(k=k,h=h,triples=4**k,boxes=nbox))
    return cases


if __name__=='__main__':
    cover=verify_cover(write_csv=True)
    print('Exact spectral cover:',cover,flush=True)
    partitions=check_partitions()
    print('Exact partitions:',partitions,flush=True)
    report={'spectral_cover':cover,'partition_checks':partitions,
            'note':'All interval inequalities use integer arithmetic. The checks do not verify the imported spectral theorem.'}
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
