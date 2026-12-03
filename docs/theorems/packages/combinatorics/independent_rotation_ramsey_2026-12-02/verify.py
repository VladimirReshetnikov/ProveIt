#!/usr/bin/env python3
"""Exact arithmetic certificate checks and optional finite-field sanity tests.
Python 3.10+, standard library only. No floating point. The proof is paper.tex.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from collections import defaultdict


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def ev(a, t):
    r = 0
    for x in reversed(a):
        r = r*t+x
    return r


def exact_certificate():
    x, y = F(2), F(3)
    A, C, D, E = x+1/x, y+1/y, x*y+1/(x*y), x/y+y/x
    p = mul([-A, 1], [-C, 1])
    u = [F(-95,144), F(-112,144), F(60,144)]
    v = [F(530,108), F(-459,108), F(90,108)]
    assert ev(u, A) == ev(v, C) == 0
    assert ev(u, D) == ev(v, D) == ev(p,D)
    assert ev(u, E) == ev(v, E) == -ev(p,E)
    assert ev(u,2) == F(-79,144) and ev(v,2) == F(-7,27)
    print('u(2), v(2):', ev(u,2), ev(v,2))
    # t^2 g(t+1/t), with g quadratic: coefficients in ascending order.
    def reciprocal(g):
        a,b,c=g
        return [c,b,a+2*c,b,c]
    M11, M12, M22 = map(reciprocal, (u,p,v))
    assert M11 == [F(60,144),F(-112,144),F(25,144),F(-112,144),F(60,144)]
    assert M12 == [F(6,6),F(-35,6),F(62,6),F(-35,6),F(6,6)]
    # Check full matrix kernel conditions at all reciprocal pairs.
    for t, d in [(x,(1,0)),(1/x,(1,0)),(y,(0,1)),(1/y,(0,1)),
                 (x*y,(1,-1)),(1/(x*y),(1,-1)),(x/y,(1,1)),(y/x,(1,1))]:
        assert ev(M11,t)*d[0]+ev(M12,t)*d[1] == 0
        assert ev(M12,t)*d[0]+ev(M22,t)*d[1] == 0
    B = [1,-2,1]
    for a,b in [(2,5),(3,10),(4,17),(9,82),(6,37),(6,13)]:
        B = mul(B,[a,-b,a])
    V = mul(B,[60,-112,25,-112,60])
    W = mul(B,[6,-35,62,-35,6])
    assert V == V[::-1] and W == W[::-1]
    delta = [V[j]*W[j-1]-W[j]*V[j-1] for j in range(1,19)]
    expected = [86345699328,50908851350784,7066320702940800,
                345445247601316800,7082444486138469000,
                66441450467934565821,293774841104519394900,
                582848222881519767900,351352762975714350942]
    assert delta[:9] == expected
    assert delta[9:] == [-d for d in reversed(expected)]
    print('Interior-deletion minors (j=1..18):')
    for j,d in enumerate(delta,1): print(f'{j:2d}: {d}')


def groups(k):
    zero=(0,)*k
    D=[zero]+[tuple(s if i==j else 0 for i in range(k)) for j in range(k) for s in (-1,1)]
    G=defaultdict(list)
    for a,b in product(D,repeat=2):
        G[tuple(x+y for x,y in zip(a,b))].append(b)
    assert len(G)==2*k*k+2*k+1
    assert sum(len({b[0] for b in bs})>1 for bs in G.values())==4*k-1
    return G


MOD=1000003

def rank_mod(cols):
    basis={}
    for v in cols:
        v=[a%MOD for a in v]
        for j in sorted(basis):
            f=v[j]
            if f:
                w=basis[j]
                for i in range(j,len(v)):
                    v[i]=(v[i]-f*w[i])%MOD
        j=next((i for i,a in enumerate(v) if a),None)
        if j is not None:
            inv=pow(v[j],-1,MOD)
            basis[j]=[(a*inv)%MOD for a in v]
            if len(basis)==len(v): return len(basis)
    return len(basis)


def jet_columns(k, S):
    G=groups(k); phase=[2,3,5,7,11,13][:k]
    mons=list(combinations_with_replacement(range(k),2))
    mids={p:i for i,p in enumerate(mons)}
    m=len(mons)
    nodes={q:__import__('functools').reduce(lambda a,b:a*b%MOD,
                   (pow(x,e,MOD) for x,e in zip(phase,q)),1) for q in G}
    assert len(set(nodes.values()))==len(nodes)
    for q,bs in G.items():
        U=[pow(nodes[q],n,MOD) for n in S]
        T=[(n*u)%MOD for n,u in zip(S,U)]
        for j in range(m):
            yield [u if i==j else 0 for u in U for i in range(m)]
        for b in bs[1:]:
            d=[a-c for a,c in zip(b,bs[0])]
            if not any(d): continue
            for j in range(k):
                coeff=[0]*m
                for i,a in enumerate(d): coeff[mids[tuple(sorted((i,j)))]]+=a
                yield [(t*a)%MOD for t in T for a in coeff]


def rank_tests():
    # Ranks at a specialization over F_p are corroboration, not proof of upper bounds.
    for S, expected in [(list(range(18)),54), (list(range(19)),56),
                        (list(range(20)),58), (list(range(0,36,2)),54),
                        ([0,1,3,4,7,11,15,20,21,22,29,30,31,39,43,45,50,63],54)]:
        rank=rank_mod(jet_columns(2,S)); assert rank==expected,(S,rank,expected)
        print(f'k=2, n={len(S)}, max index={max(S)}: rank {rank}/{3*len(S)}')
    for j in range(1,19):
        S=[n for n in range(20) if n!=j]
        rank=rank_mod(jet_columns(2,S)); assert rank==57,(j,rank)
    print('All 18 interior deletions: rank 57/57 at specialization modulo',MOD)
    S=list(range(30)) # k=3, Q=25, Q+5=30
    rank=rank_mod(jet_columns(3,S)); assert rank==180,rank
    print('k=3, n=30: rank 180/180 at specialization modulo',MOD)
    for k in range(2,7):
        G=groups(k)
        print(f'k={k}: sumset Q={len(G)}, lower guarantee={len(G)+5}, upper possible={len(G)+4*k-1}')


if __name__=='__main__':
    exact_certificate()
    rank_tests()
    print('All checks passed.')
