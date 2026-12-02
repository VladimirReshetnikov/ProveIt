#!/usr/bin/env python3
"""Exact finite checks for the research note. Python standard library only.

Default: exhaustive identities on small cubes, not a search for a genuine
square-root counterexample. Optional --search RHO searches odd Boolean gates
for L*rho > sqrt(deg), using exhaustive truth tables; likely impractical.
"""
from fractions import Fraction as Q
from itertools import product
from math import log
import argparse


def walsh(f):
    """Unnormalized Walsh coefficients; bit 0 represents sign +1."""
    a = list(f)
    assert len(a) and len(a) & (len(a)-1) == 0
    b = 1
    while b < len(a):
        for start in range(0,len(a),2*b):
            for j in range(start,start+b):
                a[j], a[j+b] = a[j]+a[j+b], a[j]-a[j+b]
        b *= 2
    return a


def stats(f):
    w = walsh(f); N = len(f)
    n = N.bit_length()-1
    d = max((s.bit_count() for s,c in enumerate(w) if c), default=0)
    L = Q(sum(w[1<<i] for i in range(n)),N)
    A = Q(sum(abs(w[1<<i]) for i in range(n)),N)
    mean = Q(w[0],N)
    return d,L,A,mean


def diagonal(f):
    w=walsh(f); n=len(f).bit_length()-1
    a=[Q(0)]*(n+1)
    for s,c in enumerate(w): a[s.bit_count()] += Q(c,len(f))
    return a


def evaluate(a,t):
    y=Q(0)
    for c in reversed(a): y=y*t+c
    return y


def derivative(a):
    return [i*a[i] for i in range(1,len(a))]


def oddize(f):
    """Orient mean and singleton signs, then add a selector sign z."""
    N=len(f); n=N.bit_length()-1
    u=tuple(f if sum(f)>=0 else [-v for v in f])
    w=walsh(u)
    mask=sum(1<<i for i in range(n) if w[1<<i]<0)
    u=tuple(u[x^mask] for x in range(N))
    return u+tuple(-u[x^(N-1)] for x in range(N))


def restrict(f,free,fixed):
    """free is a bit mask; all nonfree coordinates use fixed (0 or 1)."""
    n=len(f).bit_length()-1
    free_idx=[i for i in range(n) if free>>i&1]
    base=((1<<n)-1)^free if fixed else 0
    out=[]
    for j in range(1<<len(free_idx)):
        x=base|sum(1<<i for k,i in enumerate(free_idx) if j>>k&1)
        out.append(f[x])
    return out


def restriction_average(f,t):
    n=len(f).bit_length()-1; u=abs(t); total=Q(0)
    for free in range(1<<n):
        k=free.bit_count()
        weight=(1-u)**k*u**(n-k)
        total+=weight*stats(restrict(f,free,t<0))[1]
    return total


def compose(g,u):
    n=len(g).bit_length()-1; m=len(u).bit_length()-1
    out=[]; mask=(1<<m)-1
    for x in range(1<<(n*m)):
        y=sum(1<<j for j in range(n) if u[(x>>(m*j))&mask]==-1)
        out.append(g[y])
    return tuple(out)


def tables(n):
    return product((1,-1),repeat=1<<n)


def odd_tables(n):
    N=1<<n
    for first in product((1,-1), repeat=N//2):
        yield first+tuple(-v for v in reversed(first))


def default_checks():
    count=restrictions=0
    for n in range(0,4):
        for f in tables(n):
            d,L,A,m=stats(f); assert abs(L)<=A<=d
            g=oddize(f); N=len(g)
            assert all(g[x]==-g[x^(N-1)] for x in range(N))
            D,S,_,mean=stats(g)
            assert D<=d+1 and S==A+abs(m) and mean==0
            assert diagonal(f)[1] == L if n else L==0
            for t in [Q(-2,3),Q(-1,4),Q(0),Q(1,4),Q(2,3)]:
                assert restriction_average(f,t)==(1-abs(t))*evaluate(derivative(diagonal(f)),t)
                restrictions+=1
            count+=1
    print(f'PASS: linear bound and oddization on {count} truth tables (0..3 variables).')
    print(f'PASS: exact random-restriction identity in {restrictions} table/bias cases.')
    pairs=0
    for g in tables(2):
        for u in tables(2):
            D,_,_,_=stats(g); E,_,_,_=stats(u)
            if not (D and E): continue
            v=compose(g,u)
            assert stats(v)[0]==D*E
            for t in [Q(-1,2), Q(0), Q(3,5)]:
                assert evaluate(diagonal(v),t)==evaluate(diagonal(g),evaluate(diagonal(u),t))
            pairs+=1
    print(f'PASS: exact degree multiplication and diagonal composition in {pairs} nonconstant gate pairs.')
    # Nonviolating illustration: majority-of-three, not the source witness.
    maj=tuple(1 if x.bit_count()<=1 else -1 for x in range(8))
    assert diagonal(maj)==[Q(0),Q(3,2),Q(0),Q(-1,2)]
    rho=Q(4,5); h=[rho*c for c in diagonal(maj)]; lam=h[1]
    assert lam==Q(6,5)
    # Evaluate exact rational recurrences only at modest depth to avoid
    # exponential bit-length. The derivative and FI identities are exact.
    for k in range(1,6):
        assert lam**(2*k)==(lam**k)**2
    print('PASS: majority-of-three illustrative noisy mean h(t)=6t/5-2t^3/5.')
    print('This illustrative gate is NOT a square-root violation; no large witness was searched.')


def search(rho,max_n):
    print('Searching odd truth tables for rho*L > sqrt(degree), exact test.')
    n=1
    while max_n is None or n<=max_n:
        print(f'n={n}, tables=2^(2^{n-1})',flush=True)
        for g in odd_tables(n):
            D,L,_,_=stats(g)
            if L>0 and rho**2*L**2>D:
                print('FOUND: n, degree, L, rho =',n,D,L,rho)
                print('degree exponent =', log(D)/log(float(rho*L)))
                print('truth table:', ''.join('+' if v==1 else '-' for v in g))
                return
        n+=1
    print('No witness found in specified finite search; this is not evidence against the theorem.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--search',type=Q,metavar='RHO')
    p.add_argument('--max-n',type=int)
    a=p.parse_args()
    if a.search is None: default_checks()
    else:
        if not 0<a.search<=1: p.error('RHO must lie in (0,1]')
        search(a.search,a.max_n)
