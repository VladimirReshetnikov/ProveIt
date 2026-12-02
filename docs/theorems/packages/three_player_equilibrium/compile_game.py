#!/usr/bin/env python3
"""Exact sparse compiler and regression checks for the guarded cubic reduction.

Polynomials are dictionaries {sorted tuple of variable indices: Fraction};
() is the constant monomial. A quadratic input list uses zero-based Y indices.
Only standard-library Python is needed. Run with --out examples to save games.
The code does not attempt to decide rational Diophantine feasibility.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import argparse
import json
import random


def const(v):
    return {(): F(v)} if v else {}


def var(j):
    return {(j,): F(1)}


def add(*polys):
    out = {}
    for p in polys:
        for m, a in p.items():
            out[m] = out.get(m, F(0)) + a
    return {m: a for m, a in out.items() if a}


def scale(p, a):
    return {m: v * a for m, v in p.items() if v * a}


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = {}
    for m, a in p.items():
        for n, b in q.items():
            k = tuple(sorted(m+n))
            out[k] = out.get(k, F(0)) + a*b
    return {m: a for m, a in out.items() if a}


def power(p, k):
    out = const(1)
    for _ in range(k):
        out = mul(out, p)
    return out


def diff(p, j):
    out = {}
    for m, a in p.items():
        k = m.count(j)
        if k:
            i = m.index(j)
            out[m[:i]+m[i+1:]] = a*k
    return out


def norm1(p):
    return sum(map(abs, p.values()), F(0))


def evaluate(p, x):
    out = F(0)
    for m, a in p.items():
        term = a
        for j in m:
            term *= x[j]
        out += term
    return out


def homogeneous_substitution(p, L, T, degree):
    """T^degree p(L_1/T,...), expanded without any variable denominators."""
    Tpow = [power(T, k) for k in range(degree+1)]
    out = {}
    for m, a in p.items():
        term = scale(Tpow[degree-len(m)], a)
        for j in m:
            term = mul(term, L[j])
        out = add(out, term)
    return out


def compile_game(n, qs, eps=F(1, 2), eta=F(1, 8)):
    assert n >= 1 and qs and 0 < eps <= 1 and 0 < eta <= F(1, 4)
    for q in qs:
        for m, a in q.items():
            assert tuple(sorted(m)) == m and len(m) <= 2
            assert all(0 <= j < n for j in m) and F(a).denominator == 1
    s = len(qs); d = n+10; m = s+2; M = d+2*m+1; N = M+3
    r = eps / (16*N*N); c = F(1, M)
    X = [scale(var(j), 1/r) for j in range(d)]
    t = X[0]; h = X[1:1+n]; w = X[1+n:5+n]; z = X[5+n]
    L = [homogeneous_substitution(q, h, t, 2) for q in qs]
    L += [sub(t, add(*(power(u, 2) for u in h+w))),
          add(scale(t, 2), scale(power(z, 2), 2), const(-1))]
    f = {}
    for i, residual in enumerate(L):
        a = var(d+i); b = var(d+m+i)
        f = add(f, mul(sub(a,b), residual),
                scale(add(power(a,3), power(b,3)), F(-1,3)))
        # Identities behind the paired-multiplier lemma.
        assert diff(f,d+i) == sub(residual,power(a,2))
        assert diff(f,d+m+i) == sub(scale(residual,-1),power(b,2))
    B = max(F(1), norm1(f)); lam = r*r / (12*B)
    T = add(*(var(j) for j in range(M)))
    S = add(*(var(j) for j in range(M,N)))
    H = add(T,S); D = sub(S,scale(T,3*c))
    centered = [sub(var(j),scale(T,c)) for j in range(M-1)]
    F0 = scale(homogeneous_substitution(f,centered,T,3),lam)
    Q = sub(add(*(power(p,2) for p in centered)),scale(power(T,2),r*r))
    coeffs = [F(1),F(5,4),F(7,4)]
    vdiff = [sub(var(M+i),scale(T,c)) for i in range(3)]
    G = add(*(scale(power(v,3),-di/3) for v,di in zip(vdiff,coeffs)))
    P0 = add(F0,mul(D,Q),G)
    C0 = max(F(1),norm1(P0)); K = 30*(C0+1)/c
    P = sub(P0,scale(mul(H,power(D,2)),K))
    assert all(len(monomial)==3 for monomial in P)
    BP = max(F(1),norm1(P))
    # Verify the exact identities, not approximate numerical derivatives.
    for i in range(3):
        for j in range(i):
            expected = add(scale(power(vdiff[i],2),-coeffs[i]),
                           scale(power(vdiff[j],2), coeffs[j]))
            assert sub(diff(P,M+i),diff(P,M+j)) == expected
    assert add(*(mul(var(j),diff(P,j)) for j in range(N))) == scale(P,3)
    return dict(n=n,s=s,d=d,m=m,M=M,N=N,r=r,c=c,eps=eps,eta=eta,
                B=B,lam=lam,C0=C0,K=K,BP=BP,P=P,P0=P0,F0=F0,Q=Q,D=D,
                f=f,L=L,coeffs=coeffs)


def payoff(g, i, j, k):
    mon = tuple(sorted((i,j,k)))
    count = factorial(3)
    for v in Counter(mon).values():
        count //= factorial(v)
    return F(1,2)+g['eta']*g['P'].get(mon,F(0))/(g['BP']*count)


def equilibrium(g, p):
    assert all(v>=0 for v in p) and sum(p)==1
    P = g['P']
    val = evaluate(P,p)
    return all(evaluate(diff(P,j),p) <= 3*val for j in range(g['N']))


def lift(g,X):
    """Map any real/algebraic or rational compact X to its profile."""
    T = F(g['M'],g['N']); c=g['c']; r=g['r']; N=g['N']
    xi = [r*x for x in X]+[F(0)]*(2*g['m'])
    return [T*(c+x) for x in xi]+[T*(c-sum(xi))]+[F(1,N)]*3


class Q2:
    """Exact a+b sqrt(2), used only to check the explicit irrational witness."""
    def __init__(self,a=0,b=0): self.a=F(a); self.b=F(b)
    @staticmethod
    def coerce(x): return x if isinstance(x,Q2) else Q2(x)
    def __add__(self,other):
        o=self.coerce(other); return Q2(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self): return Q2(-self.a,-self.b)
    def __sub__(self,other): return self+-self.coerce(other)
    def __rsub__(self,other): return self.coerce(other)+-self
    def __mul__(self,other):
        o=self.coerce(other)
        return Q2(self.a*o.a+2*self.b*o.b,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def __eq__(self,other):
        o=self.coerce(other); return self.a==o.a and self.b==o.b
    def __repr__(self): return f'({self.a})+({self.b})sqrt(2)'


def validate(g, rational_X=None):
    N=g['N']; M=g['M']; P=g['P']; eps=g['eps']; eta=g['eta']
    # Full tensor (unordered storage); all permutations agree by construction.
    rows = list(combinations_with_replacement(range(N),3))
    for i,j,k in rows:
        assert F(1,2)-eta <= payoff(g,i,j,k) <= F(1,2)+eta
        assert payoff(g,i,j,k)==payoff(g,k,i,j)
    X = [Q2() for _ in range(g['d'])]
    X[g['n']+5]=Q2(0,F(1,2)); X[g['n']+6]=Q2(0,F(1,2))
    p = lift(g,X)
    assert sum(p)==1 and evaluate(P,p)==0
    assert all(evaluate(diff(P,j),p)==0 for j in range(N))
    # Each entry is a+b sqrt(2), and |sqrt(2)|<2; this certifies positivity
    # and the advertised near-uniformity without a floating-point test.
    for val in p:
        val=Q2.coerce(val)
        assert val.a-2*abs(val.b)>0
        v=N*val-1
        assert abs(v.a)+2*abs(v.b)<eps
    if rational_X is not None:
        p = lift(g,rational_X)
        assert all(v>0 and abs(N*v-1)<eps for v in p)
        assert equilibrium(g,p) and evaluate(P,p)==0
        assert all(evaluate(diff(P,j),p)==0 for j in range(N))
        # Check actual polarized payoffs at the rational witness.
        for i in range(N):
            U=sum((payoff(g,i,j,k)*p[j]*p[k] for j in range(N) for k in range(N)),F(0))
            assert U==F(1,2)
    # Finite regression tests of mass-balancing and guard-deviation estimates.
    # These supplement the proof, not exhaustive equilibrium enumeration.
    rng=random.Random(20261201)
    derivatives=[diff(P,j) for j in range(N)]
    checked=0
    for _ in range(80):
        raw=[rng.randrange(0,40) for j in range(N)]
        if not sum(raw): continue
        p=[F(x,sum(raw)) for x in raw]
        delta=evaluate(g['D'],p)
        if delta>=g['c']/10:
            donor=next(j for j in range(M,N) if p[j]>0); dest=0
        elif delta<=-g['c']/10:
            donor=next(j for j in range(M) if p[j]>0); dest=M
        else: continue
        assert evaluate(sub(derivatives[dest],derivatives[donor]),p)>0
        checked+=1
    # At exactly balanced total mass, a lone guard is never a best response.
    for i in range(3):
        p=[F(1,N)]*M+[F(0)]*3
        p[M+i]=F(3,N)
        j=next(j for j in range(3) if j!=i)
        assert evaluate(sub(derivatives[M+j],derivatives[M+i]),p)>0
    return len(rows),checked


def write_game(g, path, input_description, witness=None):
    rows=[]
    for i,j,k in combinations_with_replacement(range(g['N']),3):
        rows.append([i,j,k,str(payoff(g,i,j,k))])
    data={"input":input_description,"actions":g['N'],"indexing":"zero-based; all permutations share a payoff",
          "epsilon":str(g['eps']),"eta":str(g['eta']),
          "payoff_rows":rows,
          "real_witness_rule":"See lift() with z and first slack coordinate equal sqrt(2)/2.",
          "rational_witness":None if witness is None else [str(x) for x in witness]}
    path.write_text(json.dumps(data,indent=2)+"\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=None,help='write the two example game tensors')
    args=parser.parse_args()
    # y=2 has a compact rational lift t=1/4, h=1/2, w=0, z=1/2,
    # slack vector (1/2,1/4,1/4,1/4). The squared norm is exactly 1.
    yes=compile_game(1,[{(0,):F(1),():F(-2)}])
    X=[F(1,4),F(1,2),F(0),F(0),F(0),F(0),F(1,2),F(1,2),F(1,4),F(1,4),F(1,4)]
    assert sum(x*x for x in X)==1
    assert all(evaluate(res,[yes['r']*x for x in X])==0 for res in yes['L'])
    a,b=validate(yes,X)
    print(f'SOLUBLE y-2: {yes["N"]} actions; {a} symmetric payoff entries; {b} exact balance checks; rational and Q(sqrt2) witnesses verified.')
    # y^2+1 has no real solution, hence no rational one. It still has the
    # explicit real equilibrium from the compactification at t=0.
    no=compile_game(1,[{(0,0):F(1),():F(1)}])
    a,b=validate(no)
    print(f'INSOLUBLE y^2+1: {no["N"]} actions; {a} symmetric payoff entries; {b} exact balance checks; Q(sqrt2) witness verified.')
    print('No-rational-equilibrium assertion for insoluble input follows from the proof, not finite enumeration.')
    if args.out is not None:
        args.out.mkdir(parents=True,exist_ok=True)
        write_game(yes,args.out/'soluble.json','y-2=0',lift(yes,X))
        write_game(no,args.out/'insoluble.json','y^2+1=0 (no rational zero)')
        print('Wrote exact rational example tensors.')
    print('All regression assertions passed.')

if __name__=='__main__':
    main()
