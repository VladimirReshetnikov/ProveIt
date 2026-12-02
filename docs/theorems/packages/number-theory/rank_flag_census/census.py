#!/usr/bin/env python3
"""Exact census of linear and affine restrictions of Q(x) XOR f(Lx+b).
All vectors and labels are Python integer bitsets. No third-party dependencies.
The normalization is intentionally not a complete isometry classifier.
"""
from collections import Counter
from functools import lru_cache
from math import prod


def span_basis(vectors):
    piv = {}
    for v in vectors:
        while v:
            j = v.bit_length()-1
            if j in piv: v ^= piv[j]
            else: piv[j] = v; break
    return list(piv.values())


def split_labels(basis, label):
    """Return lifts of an image basis and a kernel basis."""
    piv, kernel = {}, []
    for v in basis:
        w = label(v)
        while w:
            j = w.bit_length()-1
            if j in piv:
                a, b = piv[j]; w ^= a; v ^= b
            else:
                piv[j] = (w,v); break
        if not w: kernel.append(v)
    return [v for w,v in piv.values()], kernel


class Form:
    def __init__(self, n, linear, pairs, marks, c=0, b=0):
        self.n, self.linear, self.pairs, self.marks = n, linear, tuple(pairs), tuple(marks)
        self.c, self.b = c,b
        self.rows = [0]*n
        for i,j in self.pairs:
            self.rows[i] ^= 1<<j; self.rows[j] ^= 1<<i

    def Q(self,x):
        s = (x & self.linear).bit_count() & 1
        for i,j in self.pairs: s ^= ((x>>i)&1) & ((x>>j)&1)
        return s

    def B(self,x,y):
        if not self.pairs:return 0
        s = 0
        while x:
            bit=x&-x; i=bit.bit_length()-1; x^=bit
            s ^= (self.rows[i]&y).bit_count()&1
        return s

    def L(self,x):
        s=0
        while x:
            bit=x&-x; i=bit.bit_length()-1; x^=bit
            s ^= self.marks[i]
        return s

    def value(self,x,f): return self.c ^ self.Q(x) ^ f[self.L(x)^self.b]


def symplectic(basis, B):
    basis=list(basis); pairs=[]
    while basis:
        pivot=next(((i,j) for i in range(len(basis)) for j in range(i+1,len(basis)) if B(basis[i],basis[j])),None)
        if pivot is None: break
        i,j=pivot; a,b=basis[i],basis[j]; pairs.append((a,b))
        basis=[v ^ (a if B(v,b) else 0) ^ (b if B(v,a) else 0) for k,v in enumerate(basis) if k not in (i,j)]
    return pairs,basis


def restrict(F,basis,x0=0):
    n=len(basis)
    lin=sum((F.Q(v)^F.B(x0,v))<<i for i,v in enumerate(basis))
    pairs=[(i,j) for i,v in enumerate(basis) for j in range(i+1,n) if F.B(v,basis[j])] if F.pairs else []
    return Form(n,lin,pairs,[F.L(v) for v in basis],F.c^F.Q(x0),F.b^F.L(x0))


def normalize(F,t):
    """State = (c,offset,core_dim,core_linear,core_pairs,core_marks,h,arf,z).
    h counts all nonsingular planes, with an anisotropic last plane iff arf=1.
    """
    pairs,R=symplectic([1<<i for i in range(F.n)],F.B) if F.pairs else ([],[1<<i for i in range(F.n)])
    N=[v for p in pairs for v in p]
    _,K=split_labels(N,F.L)
    W,_=symplectic(K,F.B)
    def project(v):
        for a,b in W: v ^= (a if F.B(v,b) else 0) ^ (b if F.B(v,a) else 0)
        return v
    S=span_basis(project(v) for v in N)
    R1,Z=split_labels(R,lambda v:F.L(v)|(F.Q(v)<<t))
    core=S+R1
    assert len(core)<=3*t+1
    G=restrict(F,core)
    arf=sum(F.Q(a)*F.Q(b) for a,b in W)&1
    assert len(core)+2*len(W)+len(Z)==F.n
    return (F.c,F.b,G.n,G.linear,G.pairs,G.marks,len(W),arf,len(Z))


def dimension(s): return s[2]+2*s[6]+s[8]


def representative(s):
    c,b,d,lin,pairs,marks,h,a,z=s
    pairs=list(pairs); marks=list(marks)+[0]*(2*h+z)
    for i in range(h): pairs.append((d+2*i,d+2*i+1))
    if a: lin |= 3<<(d+2*(h-1))
    return Form(d+2*h+z,lin,pairs,marks,c,b)


def weight(s,f):
    c,b,d,lin,pairs,marks,h,a,z=s
    core=Form(d,lin,pairs,marks,c,b)
    sig=sum(1 if core.value(x,f)==0 else -1 for x in range(1<<d))
    sig*=(-1 if a else 1)*(1<<(h+z))
    return ((1<<dimension(s))-sig)//2


@lru_cache(maxsize=None)
def transitions(s,t,affine):
    n=dimension(s)
    if n==0:return ()
    _,_,d,_,_,_,h,a,z=s
    F=representative(s)
    opts=[(0,1)]
    if h:
        signed=(-1 if a else 1)*(1<<h)
        n0=((1<<(2*h))+signed)//2-1
        n1=((1<<(2*h))-signed)//2
        if n0:
            assert h>a
            opts.append((1<<(d+1),n0))
        if n1:
            opts.append((3<<d if h>a else 1<<(d+1),n1))
    zopts=[(0,1)] + ([(1<<(d+2*h),(1<<z)-1)] if z else [])
    out=Counter()
    for l in range(1<<d):
        for w,m in opts:
            for v,j in zopts:
                lam=l|w|v
                if not lam: continue
                pivot=lam&-lam
                basis=[(1<<i) ^ (pivot if lam&(1<<i) else 0) for i in range(n) if (1<<i)!=pivot]
                for x0 in ([0,pivot] if affine else [0]):
                    new=normalize(restrict(F,basis,x0),t)
                    out[new]+=m*j
    assert sum(out.values())==((1<<n)-1)*(2 if affine else 1)
    return tuple(out.items())


def flag_count(n): return prod((1<<j)-1 for j in range(1,n+1))


def gauss_binom(n,k):
    if not 0<=k<=n:return 0
    k=min(k,n-k)
    return prod((1<<(n-i))-1 for i in range(k))//prod((1<<(k-i))-1 for i in range(k))


def census(F,f,affine=False):
    t=(len(f)-1).bit_length(); assert len(f)==1<<t
    states={normalize(F,t):1}; hist={}; sizes={}
    for k in range(F.n,-1,-1):
        raw=Counter(); sizes[k]=len(states)
        for s,m in states.items():raw[weight(s,tuple(f))]+=m
        div=flag_count(F.n-k)
        assert all(v%div==0 for v in raw.values())
        hist[k]={w:v//div for w,v in sorted(raw.items())}
        assert sum(hist[k].values())==gauss_binom(F.n,k)*(1<<(F.n-k) if affine else 1)
        if k:
            nxt=Counter()
            for s,m in states.items():
                for new,j in transitions(s,t,affine):nxt[new]+=m*j
            states=nxt
    return hist,sizes


def constrained_flags(F,f,allowed,affine=False,allowed_pairs=None):
    """Count complete flags satisfying per-level and optional adjacent weight-pair sets."""
    allowed_pairs={} if allowed_pairs is None else allowed_pairs
    t=(len(f)-1).bit_length(); f=tuple(f)
    @lru_cache(maxsize=None)
    def go(s):
        k=dimension(s)
        if k in allowed and weight(s,f) not in allowed[k]:return 0
        if not k:return 1
        return sum(m*go(ns) for ns,m in transitions(s,t,affine)
                   if k not in allowed_pairs or (weight(s,f),weight(ns,f)) in allowed_pairs[k])
    return go(normalize(F,t))
