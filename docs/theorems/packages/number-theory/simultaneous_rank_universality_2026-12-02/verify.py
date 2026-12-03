#!/usr/bin/env python3
"""Finite-algebra checks and explicit CRT compiler. Python 3.10+, stdlib only.
No elliptic-curve rank or global root-number computations are claimed.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt, prod
import json
from pathlib import Path
import random


def edges(n): return list(combinations(range(n), 2))
def edge_masks(es): return [(1 << a) | (1 << b) for a,b in es]
def independent(s, masks): return all(s & e != e for e in masks)
def parity(x): return x.bit_count() & 1

@lru_cache(None)
def spaces(n):
    """Enumerate spans as frozensets, independently of Gaussian counts."""
    level = {frozenset({0})}; result = [level]
    for k in range(n):
        level = {u | frozenset(x ^ v for x in u)
                 for u in level for v in range(1, 1 << n) if v not in u}
        result.append(level)
    return result

def support(u):
    s=0
    for x in u: s |= x
    return s

@lru_cache(None)
def gaussian(n,k):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gaussian(n-1,k) + (1 << (n-k))*gaussian(n-1,k-1)

@lru_cache(None)
def full_support(s,k):
    return sum((-1)**(s-j)*comb(s,j)*gaussian(j,k) for j in range(s+1))

def census(n,es,check=False):
    masks=edge_masks(es)
    counts=[]
    for level in spaces(n):
        h=0
        for u in level:
            good=independent(support(u),masks)
            if check:
                # The rank definition uses all vectors, not the support.
                rank=sum(1 for x in u for e in masks if x&e==e)
                assert good == (rank==0)
            h+=good
        counts.append(h)
    return counts

def check_graph(n,es):
    masks=edge_masks(es)
    c=census(n,es,True)
    i=Counter(s.bit_count() for s in range(1 << n) if independent(s,masks))
    assert c==[sum(i[s]*full_support(s,k) for s in range(k,n+1)) for k in range(n+1)]
    recovered={}
    for k in range(n,-1,-1):
        recovered[k]=c[k]-sum(recovered[s]*full_support(s,k) for s in range(k+1,n+1))
    assert all(recovered[k]==i[k] for k in range(n+1))
    assert max(k for k in range(n+1) if c[k])==max(i)
    if n: assert c[1]==sum(i.values())-1
    return c

def pad_coefficient(k,t,j):
    a=gaussian(t,k-j)
    return a*(1 << (j*(t-k+j))) if a else 0

def solve(matrix,rhs):
    a=[[Fraction(x) for x in row]+[Fraction(y)] for row,y in zip(matrix,rhs)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        z=a[j][j]; a[j]=[v/z for v in a[j]]
        for i in range(n):
            if i!=j:
                z=a[i][j]; a[i]=[x-z*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]

def pad_check(n,es,k):
    c=census(n,es)
    matrix=[[pad_coefficient(k,t,j) for j in range(k+1)] for t in range(k+1)]
    rhs=[census(n+t,es)[k] for t in range(k+1)]
    assert all(sum(matrix[t][j]*c[j] for j in range(k+1))==rhs[t] for t in range(k+1))
    assert solve(matrix,rhs)==c[:k+1]


def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def primes():
    yield 2
    p=3
    while True:
        if prime(p): yield p
        p+=2

def crt(congruences):
    x,mod=0,1
    for a,m in congruences:
        x+=mod*((a-x)*pow(mod,-1,m)%m)
        mod*=m
    return x or mod

def legbit(u,p):
    assert u%p
    return int(pow(u%p,(p-1)//2,p)!=1)

def local_bits(d,p):
    a=0
    while d%p==0: d//=p; a^=1
    return (a,legbit(d,p))

def compile_graph(n,es):
    """Return explicit root-number instance; edges and vertices zero-indexed."""
    es=sorted(tuple(sorted(e)) for e in es)
    assert n>=2 and es and len(set(es))==len(es) and all(0<=a<b<n for a,b in es)
    m=len(es); P=[]
    for p in primes():
        if p%4==1: P.append(p)
        if len(P)==3*m: break
    Bs=[]; deltas=[]; gates={}
    for i,(a,b) in enumerate(es):
        own=P[3*i:3*i+3]
        congr=[(1,2)]
        for p in P:
            if p in own: congr.append((p,p*p))
            else: congr.append((next(u for u in range(1,p) if (1+432*u)%p),p))
        B=crt(congr); Bs.append(B); deltas.append(-B*(1+432*B))
        for p,g in zip(own,[(a,b),(a,None),(b,None)]): gates[p]=g
    M=prod(abs(d) for d in deltas)
    for p in P:
        while M%p==0: M//=p
    ls=[]
    for p in primes():
        if p!=2 and p not in P and M%p: ls.append(p)
        if len(ls)==n: break
    ds=[]
    for j in range(n):
        congr=[(1,8*M)]
        for p,(a,b) in gates.items():
            bit1=int(j==a); bit2=int(j==b)
            u=1 if not bit2 else next(u for u in range(1,p) if legbit(u,p))
            congr.append((p**bit1*u,p*p))
        congr.extend((p if j==h else 1,p*p) for h,p in enumerate(ls))
        ds.append(crt(congr))
    return dict(n=n,edges=es,private_control_primes=P,curves_B=Bs,discriminants=deltas,
                remaining_discriminant_product=M,private_generator_primes=ls,generators=ds,
                gates={str(p):g for p,g in gates.items()},
                note='E_i: y^2+xy=x^3+B_i. Root-number encoding only; ranks are not certified.')

def check_compiled(z):
    n=z['n']; es=z['edges']; P=z['private_control_primes']; ds=z['generators']; M=z['remaining_discriminant_product']
    for i,B in enumerate(z['curves_B']):
        d=-B*(1+432*B); assert d==z['discriminants'][i] and d%2
        for j,p in enumerate(P):
            assert (d%p==0)==(j//3==i)
            if j//3==i: assert d%(p*p)
    for j,d in enumerate(ds):
        assert d%(8*M)==1
        for h,l in enumerate(z['private_generator_primes']):
            assert d%(l*l)==(l if j==h else 1)
        for p in P:
            a,b=z['gates'][str(p)]; assert local_bits(d,p)==(int(j==a),int(j==b))
    for x in range(1<<n):
        d=prod(ds[j] for j in range(n) if x>>j&1)
        for i,(a,b) in enumerate(es):
            s=0
            for p in P[3*i:3*i+3]:
                u,v=local_bits(d,p); s^=u|v
            assert s==((x>>a&1)&(x>>b&1))


def walsh(a):
    a=list(a); h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h): a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a

def walsh_check(rng):
    r,m=rng.randint(1,8),rng.randint(1,5)
    A,B,C=(rng.randrange(1<<r) for _ in range(3))
    polys=[(rng.randrange(2),rng.randrange(1<<r),[rng.randrange(2) for _ in edges(r)],rng.randrange(2)) for _ in range(m)]
    def q(x,i):
        c,l,coeff,eps=polys[i]
        return c^parity(x&l)^(sum(t*((x>>a&1)&(x>>b&1)) for t,(a,b) in zip(coeff,edges(r)))&1)^(eps*parity(x&A)*parity(x&B)*parity(x&C))
    values=[sum(q(x,i)<<i for i in range(m)) for x in range(1<<r)]
    direct=Counter(values)
    sums=[sum(1-2*parity(u&b) for b in values) for u in range(1<<m)]
    assert walsh(sums)==[direct[b]*(1<<m) for b in range(1<<m)]


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--output',default='example_instance.json'); args=ap.parse_args()
    rng=random.Random(20261202); ngraphs=0
    for n in range(5):
        all_edges=edges(n)
        for mask in range(1<<len(all_edges)):
            es=[e for j,e in enumerate(all_edges) if mask>>j&1]
            check_graph(n,es); ngraphs+=1
    for n in (5,6):
        for _ in range(12):
            es=[e for e in edges(n) if rng.randrange(2)]; check_graph(n,es); ngraphs+=1
    print(f'Graph-support equivalence, census and inverse: {ngraphs} graphs passed.')
    for n,k in [(2,1),(2,2),(3,2),(3,3),(4,2)]:
        es=[e for e in edges(n) if rng.randrange(2)]; pad_check(n,es,k)
    print('Isolated-vertex padding and exact interpolation: 5 cases passed.')
    for _ in range(100): walsh_check(rng)
    print('Shared-cubic joint Walsh inversion: 100 randomized cases passed.')
    for n,es in [(2,[(0,1)]),(4,[(0,1),(2,3)]),(4,[(0,1),(0,2)])]:
        z=compile_graph(n,es); check_compiled(z)
    example=compile_graph(4,[(0,1),(0,2)]); check_compiled(example)
    Path(args.output).write_text(json.dumps(example,indent=2)+'\n')
    print('CRT compiler: 3 explicit instances; all local classes and gate truth tables passed.')
    print('No analytic or global root-number computations performed.')

if __name__=='__main__': main()
