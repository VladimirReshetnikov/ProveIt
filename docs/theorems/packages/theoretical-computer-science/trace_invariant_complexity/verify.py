#!/usr/bin/env python3
"""Exact finite checks for the squarefree jet and colored-cycle lemmas.
Uses only the Python standard library. This is not a matrix multiplication
speed benchmark, a proof assistant, or an upstream theorem verifier.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
import random
import json


class Jet:
    """Sparse coefficient map in Q[t_0,...,t_(d-1)]/(t_i^2)."""
    def __init__(self, d, data=0):
        self.d = d
        if isinstance(data, Jet):
            assert data.d == d
            self.c = dict(data.c)
        elif isinstance(data, dict):
            self.c = {k:F(v) for k,v in data.items() if v}
        else:
            self.c = {0:F(data)} if data else {}
    def coerce(self, x):
        return x if isinstance(x, Jet) else Jet(self.d,x)
    def __add__(self, x):
        x=self.coerce(x); out=dict(self.c)
        for k,v in x.c.items(): out[k]=out.get(k,0)+v
        return Jet(self.d,out)
    __radd__=__add__
    def __neg__(self): return Jet(self.d,{k:-v for k,v in self.c.items()})
    def __sub__(self,x): return self+-self.coerce(x)
    def __rsub__(self,x): return self.coerce(x)+-self
    def __mul__(self,x):
        x=self.coerce(x); out={}
        for a,u in self.c.items():
            for b,v in x.c.items():
                if not a&b: out[a|b]=out.get(a|b,0)+u*v
        return Jet(self.d,out)
    __rmul__=__mul__
    def inverse(self):
        v=self.c.get(0,0)
        if not v: raise ZeroDivisionError('nonunit jet')
        x=(self-v)*(-1/v); t=Jet(self.d,1); out=t
        for _ in range(self.d): t=t*x; out=out+t
        return out*(1/v)
    def __truediv__(self,x): return self*self.coerce(x).inverse()
    def __pow__(self,n):
        assert n>=0
        p=Jet(self.d,1)
        for _ in range(n): p=p*self
        return p
    def coeff(self,k): return self.c.get(k,F(0))
    def __eq__(self,x): return self.c==self.coerce(x).c
    def __repr__(self): return f'Jet({self.d},{self.c})'


def matmul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def tr(a): return sum(a[i][i] for i in range(len(a)))

def trace_word(x,w):
    a=x[w[0]]
    for i in w[1:]: a=matmul(a,x[i])
    return tr(a)


def rotations(w): return [w[i:]+w[:i] for i in range(len(w))]

def canon(w,symmetric):
    r=rotations(w)
    if symmetric:r+=rotations(w[::-1])
    return min(r)

def multiplicity(w,symmetric):
    r=rotations(w)
    if symmetric and len(w)>1:r+=rotations(w[::-1])
    return sum(v==w for v in r)


def cycle_tuple(words,symmetric,m,blocks=None,background=None):
    """Disjoint block cycles; each abstract edge has a distinct jet variable."""
    d=sum(map(len,words)); bc=len(background[0]) if background else 0
    specs=[]; base=bc
    for wi,w in enumerate(words):
        mats=blocks[wi] if blocks else [[[1]] for _ in w]
        n=len(mats[0]); assert all(len(a)==n and len(a[0])==n for a in mats)
        specs.append((base,w,mats,n)); base+=len(w)*n
    x=[[[Jet(d,0) for _ in range(base)] for _ in range(base)] for _ in range(m)]
    if background:
        for col in range(m):
            for i in range(bc):
                for j in range(bc):x[col][i][j]=Jet(d,background[col][i][j])
    e=0
    for base,w,mats,n in specs:
        for j,(color,a) in enumerate(zip(w,mats)):
            p=base+j*n; q=base+((j+1)%len(w))*n
            t=Jet(d,{1<<e:1});e+=1
            for u in range(n):
                for v in range(n):
                    x[color][p+u][q+v]+=t*a[u][v]
                    if symmetric and p!=q:x[color][q+v][p+u]+=t*a[u][v]
    return x,d


def verify():
    rng=random.Random(20261202); stats=Counter()
    for d in range(1,7):
        for _ in range(30):
            a=Jet(d,{k:rng.randint(-3,3) for k in range(1<<d)})+5
            assert a*a.inverse()==1
            stats['jet_unit_inverse']+=1
    for sym in (False,True):
        for d in range(1,6):
            for _ in range(8):
                w=canon(tuple(rng.randrange(2) for _ in range(d)),sym)
                x,_=cycle_tuple([w],sym,2)
                for k in range(1,6):
                    # check all short color sequences including mismatches
                    for v in product(range(2),repeat=k):
                        y=trace_word(x,v); h=0
                        if k==d and canon(v,sym)==w:
                            h=multiplicity(w,sym)
                        assert y==Jet(d,{(1<<d)-1:h}), (sym,w,v,y,h)
                        stats['single_cycle_word_identity']+=1
        for _ in range(40):
            words=[canon(tuple(rng.randrange(2) for _ in range(rng.randint(1,3))),sym) for _ in range(rng.randint(2,3))]
            x,d=cycle_tuple(words,sym,2); full=(1<<d)-1
            traces={w:trace_word(x,w) for w in set(words)}
            from math import factorial
            r=Jet(d,1); expect=1
            for w,e in Counter(words).items():
                r=r*traces[w]**e
                expect*=factorial(e)*multiplicity(w,sym)**e
            assert r.coeff(full)==expect
            # Remove one component's factor: cannot cover all edges.
            r=Jet(d,1)
            for w in words[1:]:r=r*traces[w]
            assert r.coeff(full)==0
            stats['disjoint_cycle_monomial']+=2
    for sym in (False,True):
        for d in range(3,6):
            for _ in range(12):
                w=canon(tuple(rng.randrange(2) for _ in range(d)),sym)
                n=2
                abc=[[[rng.randint(-3,3) for _ in range(n)] for _ in range(n)] for _ in range(3)]
                I=[[int(i==j) for j in range(n)] for i in range(n)]
                blocks=[abc+[I]*(d-3)]
                x,_=cycle_tuple([w],sym,2,blocks)
                expected=multiplicity(w,sym)*tr(matmul(matmul(*abc[:2]),abc[2]))
                full=(1<<d)-1
                assert trace_word(x,w)==Jet(d,{full:expected})
                # Rational expression: R(z,u)=(z^2+3z+1)/(2+z+u^2)
                # For all d>=3 the quadratic word has no squarefree increment.
                # Background uses zero diagonal and symmetric matrices (also valid directed).
                bg=[[[0,1],[1,0]],[[0,2],[2,0]]]
                xb,_=cycle_tuple([w],sym,2,blocks,bg)
                z=trace_word(xb,w); u=trace_word(xb,(0,0))
                z0=F(trace_word(bg,w)); u0=F(trace_word(bg,(0,0)))
                assert z==Jet(d,{0:z0,full:expected})
                assert u==Jet(d,u0)
                den=2+z0+u0*u0
                if not den: continue
                deriv=((2*z0+3)*den-(z0*z0+3*z0+1))/(den*den)
                y=(z*z+3*z+1)/(2+z+u*u)
                assert y.coeff(full)==deriv*expected
                assert all(k in (0,full) for k in y.c)
                stats['matrix_cycle_and_rational_readout']+=1
    # Commutator identity, independent ordinary matrix computation.
    for _ in range(40):
        def symzero(n):
            a=[[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i):a[i][j]=a[j][i]=rng.randint(-4,4)
            return a
        h,j=symzero(4),symzero(4); hj=matmul(h,j); jh=matmul(j,h)
        e=sum((hj[i][k]-jh[i][k])**2 for i in range(4) for k in range(4))
        assert e==2*trace_word([h,j],(0,0,1,1))-2*trace_word([h,j],(0,1,0,1))
        stats['commutator_energy']+=1
    return dict(sorted(stats.items()))

if __name__=='__main__':
    result=verify()
    print(json.dumps({'status':'PASS','checks':result,'total':sum(result.values()),'seed':20261202,'scope':'Finite exact identities only; no upstream proof or asymptotic benchmark.'},indent=2))
