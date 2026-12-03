#!/usr/bin/env python3
"""Exact rational compiler for strictly feasible rational matrix subspaces.

Usage: python verify.py [--input pencil.json] [--out output.json]
Input JSON: {"basis": [matrix,...], "witness": matrix}, rational entries as
integers or strings. By default compile two examples. The four-squares search
is elementary and intentionally not optimized for large integer denominators.
"""
import argparse
import functools
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import sympy as sp


def frac(x):
    return F(str(x))


def matrix(x):
    return sp.Matrix([[sp.Rational(str(a)) for a in row] for row in x])


def ldlt(M):
    assert M == M.T
    L, D = M.LDLdecomposition(hermitian=False)
    assert L * D * L.T == M and all(D[i, i] > 0 for i in range(M.rows))
    return L, D


@functools.lru_cache(None)
def four_squares(r):
    r = F(r)
    assert r > 0
    # r=a/b = (ab)/b^2. Lagrange guarantees a representation of ab.
    m = r.numerator * r.denominator
    pairs = {}
    for a in range(math.isqrt(m) + 1):
        for b in range(a, math.isqrt(m - a*a) + 1):
            pairs.setdefault(a*a+b*b, (a,b))
    for s, (a,b) in pairs.items():
        if m-s in pairs:
            c,d = pairs[m-s]
            z = tuple(F(x, r.denominator) for x in (a,b,c,d))
            assert sum(x*x for x in z) == r
            return z
    raise AssertionError('four-square theorem violated')


def quaternion(z):
    a,b,c,d = z
    Q = [[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]]
    assert all(sum(Q[h][i]*Q[h][j] for h in range(4)) ==
               (sum(x*x for x in z) if i==j else 0)
               for i in range(4) for j in range(4))
    return Q


def gram_factor(R, k):
    n = R.rows
    L,D = ldlt(R)
    cols = []
    for a in range(n):
        for z in four_squares(frac(D[a,a])):
            cols.append(tuple(frac(L[b,a])*z for b in range(n)))
    assert len(cols) <= k
    return tuple(cols + [(F(0),)*n]*(k-len(cols)))


def flatten(cols):
    return tuple(itertools.chain.from_iterable(cols))


def base_frames(n, k):
    """Finite rational frames XX^T=I, forcing all constant quadratics
    to have repeated diagonal blocks and zero off-diagonal blocks."""
    assert k >= n+1
    e = [tuple(F(int(a==b)) for b in range(n)) for a in range(n)]
    zero = (F(0),)*n
    def scale(s, u): return tuple(s*x for x in u)
    def add(u,v): return tuple(x+y for x,y in zip(u,v))
    def place(i,j,u,v,completion):
        X = [zero]*k
        X[i], X[j] = u,v
        slots = [h for h in range(k) if h not in (i,j)]
        assert len(completion) <= len(slots)
        for h,w in zip(slots,completion): X[h] = w
        return tuple(X)
    yield tuple(e + [zero]*(k-n))
    for i,j in itertools.combinations(range(k),2):
        for a in range(n):
            for b in range(n):
                if a==b:
                    u,v=scale(F(3,5),e[a]),scale(F(4,5),e[a])
                else:
                    u,v=e[a],e[b]
                rest=[e[c] for c in range(n) if c not in (a,b)]
                for s,t in itertools.product((1,-1), repeat=2):
                    yield place(i,j,scale(s,u),scale(t,v),rest)
    for j in range(1,k):
        for a in range(n):
            rest=[e[c] for c in range(n) if c!=a]
            yield place(0,j,e[a],zero,rest)
            yield place(0,j,zero,e[a],rest)
        for a,b in itertools.combinations(range(n),2):
            u=add(scale(F(3,5),e[a]),scale(F(4,5),e[b]))
            v=add(scale(F(-4,5),e[a]),scale(F(3,5),e[b]))
            rest=[v]+[e[c] for c in range(n) if c not in (a,b)]
            yield place(0,j,u,zero,rest)
            yield place(0,j,zero,u,rest)


def gram(cols):
    n=len(cols[0])
    return [[sum(c[a]*c[b] for c in cols) for b in range(n)] for a in range(n)]


def congruence_transform(G,k):
    """Returns rational Q with Q^TQ=I_k tensor G; coordinate order is columns."""
    n=G.rows
    L,D=ldlt(G)
    P=L.T
    P=[[frac(P[i,j]) for j in range(n)] for i in range(n)]
    Qs=[quaternion(four_squares(frac(D[i,i]))) for i in range(n)]
    def transform(cols):
        Y=[[sum(P[a][b]*col[b] for b in range(n)) for a in range(n)] for col in cols]
        Z=[[F(0)]*n for _ in range(k)]
        for h in range(0,k,4):
            for a in range(n):
                for i in range(4):
                    Z[h+i][a]=sum(Qs[a][i][j]*Y[h+j][a] for j in range(4))
        return flatten(Z)
    return transform


def mod_rank_select(points, target, p=1000003):
    """Select target independent outer-product differences modulo prime p.
    If rational denominators are invertible, this certifies rank >= target over Q.
    """
    N=len(points[0]); i,j=np.triu_indices(N)
    @functools.lru_cache(None)
    def residue(x): return (x.numerator*pow(x.denominator,-1,p))%p
    V=np.array([[residue(x) for x in v] for v in points],dtype=np.int64)
    A=(V[:,i]*V[:,j])%p
    A=(A[1:]-A[0])%p
    idx=np.arange(1,len(points))
    rank=0
    pivots=[]
    for col in range(A.shape[1]):
        candidates=np.flatnonzero(A[rank:,col])
        if len(candidates)==0: continue
        a=rank+int(candidates[0])
        if a!=rank:
            A[[rank,a]]=A[[a,rank]]
            idx[[rank,a]]=idx[[a,rank]]
        A[rank,col:]=(A[rank,col:]*pow(int(A[rank,col]),-1,p))%p
        nz=np.flatnonzero(A[rank+1:,col])+rank+1
        if nz.size:
            A[nz,col:]=(A[nz,col:]-A[nz,col,None]*A[rank,col:])%p
        pivots.append(col)
        rank+=1
        if rank==target: return [0]+[int(i) for i in idx[:rank]],p,pivots
    raise ArithmeticError(f'rank mod {p} only {rank}, expected {target}; try another prime')


def compile_space(basis,witness):
    B=[matrix(b) for b in basis]; G=matrix(witness); n=G.rows
    assert n>=1 and G.cols==n
    assert B and all(b.shape==(n,n) and b==b.T for b in B)
    ldlt(G)
    pairs=list(itertools.combinations_with_replacement(range(n),2))
    rows=sp.Matrix([[b[a,c] for a,c in pairs] for b in B])
    assert rows.rank()==len(B)
    assert rows.col_join(sp.Matrix([[G[a,c] for a,c in pairs]])).rank()==len(B)
    G=G/sp.trace(G)
    # Frobenius pairing: off-diagonal entries counted twice.
    constraints=sp.Matrix([[b[a,c]*(1 if a==c else 2) for a,c in pairs] for b in B])
    Hs=[]
    for h in constraints.nullspace():
        H=sp.zeros(n)
        for (a,c),v in zip(pairs,h): H[a,c]=H[c,a]=v
        Hs.append(H)
    k=4*n; N=n*k; D=N*(N+1)//2
    frames=list(base_frames(n,k)); identity=sp.eye(n)
    for H in Hs:
        maxrow=max(sum(abs(H[a,c]) for c in range(n)) for a in range(n))
        eps=sp.Rational(1,2*(1+int(sp.ceiling(maxrow))))
        R=identity+eps*H
        cols=gram_factor(R,k)
        assert matrix(gram(cols))==R
        frames.append(cols)
    frames=list(dict.fromkeys(frames))
    # Exact upper rank bound from every row's annihilation by the target space.
    Bf=[[[frac(b[a,c]) for c in range(n)] for a in range(n)] for b in B]
    for cols in frames:
        R=gram(cols)
        for b in Bf:
            assert sum(b[a][c]*(R[a][c]-int(a==c)) for a in range(n) for c in range(n))==0
    target=D-len(B)
    points=[flatten(cols) for cols in frames]
    for p in (1000003,1000033,1000037,1000039):
        assert sp.isprime(p)
        try:
            selected,p,pivots=mod_rank_select(points,target,p)
            break
        except (ValueError,ArithmeticError):
            continue
    else:
        raise ArithmeticError('no modular rank certificate found using preset primes')
    transform=congruence_transform(G,k)
    normalized=[transform(frames[i]) for i in selected]
    assert all(sum(x*x for x in v)==1 for v in normalized)
    # Every representative also denotes its negative. No two are ± equal:
    # independent differences would otherwise contain duplicate or zero rows.
    assert len(set(normalized)|{tuple(-x for x in v) for v in normalized})==2*len(normalized)
    return {"n":n,"k":k,"ambient_dimension":N,"subspace_dimension":len(B),
            "candidate_frames":len(frames),"required_rank":target,"verified_rank":target,
            "prime":p,"pivot_columns_zero_based":pivots,
            "point_count":2*len(normalized),"normalized_witness":str_matrix(G),
            "basis":[str_matrix(b) for b in B],
            "pre_normalization_representatives":[list(map(str,points[i])) for i in selected],
            "unit_sphere_representatives":[list(map(str,v)) for v in normalized],
            "include_negatives":True,
            "note":"Rank over Q is certified by modular lower bound and exact annihilation upper bound. Include each listed representative and its negative."}


def str_matrix(M):
    return [[str(M[a,b]) for b in range(M.cols)] for a in range(M.rows)]


def examples():
    # Cone over the 3x3 elliptope: nonpolyhedral, dimension four, not a full PSD cone.
    n=3; I=sp.eye(n); B=[I]
    for a,b in itertools.combinations(range(n),2):
        E=sp.zeros(n); E[a,b]=E[b,a]=1; B.append(E)
    return {"elliptope3":(B,I),"full_psd2":([sp.Matrix([[1,0],[0,0]]),sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,0],[0,1]])],sp.eye(2))}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path); p.add_argument('--out',type=Path,default=Path('certificates.json'))
    args=p.parse_args()
    if args.input:
        d=json.loads(args.input.read_text()); data={'custom':(d['basis'],d['witness'])}
    else:
        data={key:([str_matrix(b) for b in bs],str_matrix(G)) for key,(bs,G) in examples().items()}
    out={}
    for name,(basis,G) in data.items():
        res=compile_space(basis,G); out[name]=res
        print(name, {key:res[key] for key in ('n','k','ambient_dimension','subspace_dimension','candidate_frames','required_rank','verified_rank','prime','point_count')},flush=True)
    args.out.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__': main()
