#!/usr/bin/env python3
"""Numerical corroboration, not a proof of the prime-density theorem.
All finite-field order tests use the actual modular arithmetic in F_p[i].
Only the displayed large-cutoff product estimate uses floating point.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, isqrt, prod


def sieve(n):
    spf = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if spf[p] == p:
            for j in range(p*p, n+1, p):
                if spf[j] == j:
                    spf[j] = p
    return spf, [p for p in range(2,n+1) if spf[p] == p]


def factors(n, spf):
    out = []
    while n > 1:
        q = spf[n]
        out.append(q)
        while n % q == 0:
            n //= q
    return out


def mul(a,b,p):
    x,y=a; z,w=b
    return ((x*z-y*w)%p, (x*w+y*z)%p)


def power(a,n,p):
    res=(1,0)
    while n:
        if n&1:
            res=mul(res,a,p)
        a=mul(a,a,p)
        n//=2
    return res


def local(r,l):
    return 1-(1-Fraction(l-1,l)**r)/ (l-1)


def interval(r, qs, B, primes):
    value=Fraction(1,2**r)
    for l in primes:
        if l>B: break
        if l != 2 and l not in qs:
            value *= local(r,l)
    return value*(1-Fraction(r,B)),value


def approx(r, qs, primes, B):
    value=2.0**(-r)
    for l in primes:
        if l>B: break
        if l != 2 and l not in qs:
            value *= 1-(1-(1-1/l)**r)/(l-1)
    return value


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,default=200000)
    ap.add_argument('--product-cutoff',type=int,default=1000000)
    args=ap.parse_args()
    n=max(args.limit+2,args.product_cutoff,2000)
    spf,primes=sieve(n)
    reps=[(2,1),(3,2),(4,1),(5,2)]
    qs=[a*a+b*b for a,b in reps]
    assert len(set(qs))==len(qs) and all(spf[q]==q and q%4==1 for q in qs)
    for r in range(1,len(reps)+1):
        for l in primes[:50]:
            if l>2:
                finite=1+sum(Fraction(comb(r,k)*(-1)**k, (l-1)*l**k) for k in range(1,r+1))
                assert finite == local(r,l)
    print('Euler-product identity: exact rational checks passed for r=1..4 and first 49 odd primes.')
    checkpoints=sorted(set([args.limit//10,args.limit//2,args.limit]))
    counts=[[0,0] for _ in reps]
    totals=[0,0]
    rows=[]; k=0
    checked=0
    for p in primes:
        if p>args.limit: break
        while k<len(checkpoints) and p>checkpoints[k]:
            rows.append((checkpoints[k],totals.copy(),[c.copy() for c in counts])); k+=1
        if p==2 or p in qs: continue
        chi=1 if p%4==1 else -1
        bucket=0 if chi==1 else 1
        totals[bucket]+=1
        M=p-chi
        divisors=factors(M,spf)
        prefix=True
        for j,(a,b) in enumerate(reps):
            q=qs[j]
            inv=pow(q,-1,p)
            u=((a*a-b*b)*inv%p, 2*a*b*inv%p)
            assert (u[0]**2+u[1]**2)%p==1
            assert power(u,M,p)==(1,0)
            # Evaluate index divisibility directly, not via the density formula.
            bad2=power(u,M//2,p)==(1,0)
            nonsquare=pow(q,(p-1)//2,p)==p-1
            assert bad2 != nonsquare
            if nonsquare: assert M%q != 0
            generator=all(power(u,M//l,p)!=(1,0) for l in divisors)
            prefix &= generator
            if prefix: counts[j][bucket]+=1
            checked+=1
    while k<len(checkpoints):
        rows.append((checkpoints[k],totals.copy(),[c.copy() for c in counts])); k+=1
    print(f'Checked {checked} point/prime pairs: norm, full group order, quadratic obstruction and excluded-prime test passed.')
    print('All counts exclude p=2 and q=5,13,17,29 for comparability across rows.')
    print('Euler products: exact interval at cutoff 2000; numerical estimate at large cutoff.')
    for r in range(1,len(reps)+1):
        lo,hi=interval(r,qs[:r],2000,primes)
        est=approx(r,qs[:r],primes,args.product_cutoff)
        assert float(lo)<=est<=float(hi)
        print(f'r={r}, q={qs[:r]}, certified interval approximately [{float(lo):.9f}, {float(hi):.9f}], estimate={est:.9f}')
    for limit,t,c in rows:
        print(f'\np<={limit}: good split={t[0]}, good inert={t[1]}')
        print('r    split    inert    overall frequency    relative split    relative inert')
        for j,(a,b) in enumerate(c,1):
            print(f'{j} {a:8d} {b:8d} {(a+b)/sum(t):18.8f} {a/t[0]:17.8f} {b/t[1]:17.8f}')

if __name__=='__main__':
    main()
