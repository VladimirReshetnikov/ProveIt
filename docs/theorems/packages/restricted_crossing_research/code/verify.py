#!/usr/bin/env python3
"""Exact finite checks for the manuscript; standard library only.
Not a verification of the imported spectral price or shifted crossing theorems.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod


def signed_square(G, signs):
    return sum(signs[i]*signs[j]*G[i][j] for i in range(len(G)) for j in range(len(G)))


def check_gram():
    cuts = [(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1)]
    count = 0
    for a in map(F, range(1, 9)):
        for b in map(F, range(int(a), 13)):
            for j in range(33):
                r = a + 2*b*F(j,32)
                x = (r-a)/2
                y2 = b*b-x*x
                assert y2 >= 0
                # G = h h^T + y^2 k k^T, hence PSD exactly.
                h = (-a,x,x); k = (0,1,-1)
                G = [[h[i]*h[j]+y2*k[i]*k[j] for j in range(3)] for i in range(3)]
                assert [G[i][i] for i in range(3)] == [a*a,b*b,b*b]
                f2 = 4*b*b-r*r+2*a*r
                assert [signed_square(G,s) for s in cuts] == [(r-2*a)**2,r*r,f2,f2]
                if 2*a <= r < a+2*b:
                    alpha2 = (r-a)**2
                    beta2 = 4*b*b-alpha2
                    assert alpha2 > 0 and beta2 > 0
                    assert alpha2+beta2 == 4*b*b
                    assert (r-2*a)**2+r*r == 2*(alpha2+a*a)
                    assert f2 == beta2+a*a
                    assert r-2*a+2*a == r
                count += 1
    for a,b,r in [(1,1,2),(1,6,9),(2,12,18),(3,18,27)]:
        assert r*r-a*r-2*b*b == 0
        assert 2*a <= r < a+2*b
        assert 4*b*b-r*r+2*a*r == r*r
    print(f'PASS: {count} exact rational Gram/energy-budget certificates; 4 exact common-root examples.')


def rank_mod(M, p):
    M = [list(row) for row in M]
    rows = len(M); cols = len(M[0]); k = 0
    for j in range(cols):
        pivot = next((i for i in range(k,rows) if M[i][j] % p), None)
        if pivot is None: continue
        M[k],M[pivot] = M[pivot],M[k]
        inv = pow(M[k][j] % p,-1,p)
        M[k] = [(v*inv)%p for v in M[k]]
        for i in range(k+1,rows):
            c = M[i][j]%p
            if c: M[i] = [(u-c*v)%p for u,v in zip(M[i],M[k])]
        k += 1
        if k == rows: break
    return k


def flatten(T, dims, signs):
    labels = list(product(*(range(d) for d in dims)))
    M=[]
    for left in labels:
        row=[]
        for right in labels:
            plus = tuple(left[i] if s==1 else right[i] for i,s in enumerate(signs))
            minus = tuple(right[i] if s==1 else left[i] for i,s in enumerate(signs))
            row.append(T[plus,minus])
        M.append(row)
    return M


def check_transfer():
    rng=Random(20261201); count=0; tight=0
    for p in (2,3,5,101):
        for dims in ((2,2,2),(2,3,2),(2,2,2,2)):
            m=len(dims); labels=list(product(*(range(d) for d in dims)))
            for trial in range(12):
                old=tuple(rng.choice((-1,1)) for _ in dims)
                k=rng.randint(1,3)
                U=[{a:rng.randrange(p) for a in labels} for _ in range(k)]
                V=[{a:rng.randrange(p) for a in labels} for _ in range(k)]
                T={}
                for plus in labels:
                    for minus in labels:
                        left=tuple(plus[i] if s==1 else minus[i] for i,s in enumerate(old))
                        right=tuple(minus[i] if s==1 else plus[i] for i,s in enumerate(old))
                        T[plus,minus]=sum(U[j][left]*V[j][right] for j in range(k))%p
                rold=rank_mod(flatten(T,dims,old),p)
                assert rold<=k
                for new in product((-1,1), repeat=m):
                    factor=prod(d*d for d,s,t in zip(dims,old,new) if s!=t)
                    rnew=rank_mod(flatten(T,dims,new),p)
                    assert rnew<=rold*factor
                    if new!=old and factor>1 and rold>0 and rnew==rold*factor: tight+=1
                    count+=1
    print(f'PASS: {count} finite-field rank-transfer checks ({tight} nontrivial equalities).')


def check_two_cut():
    count=0
    for a,b in product(range(1,8),repeat=2):
        S=a*a+b*b; M=a+b
        for p,q in product([F(i,4) for i in range(4*M)],repeat=2):
            if p*p+q*q >= 2*S: continue
            # Choose midpoint of intersection, which is nonempty by theorem.
            lo=max(F(-2*a*b),p*p-S); hi=min(F(2*a*b),S-q*q)
            assert lo<hi
            z=(lo+hi)/2
            assert -2*a*b <= z <= 2*a*b
            assert S+z>p*p and S-z>q*q
            count+=1
    print(f'PASS: {count} exact rational two-cut obstruction instances.')


def check_counts():
    counts=[]
    for k in range(1,6):
        m=3*k
        allowed=0; total=0
        # Choose first global sign positive to quotient by common reversal.
        for tail in product((-1,1),repeat=m-1):
            s=(1,)+tail; total+=1
            if all(len(set(s[3*j:3*j+3]))>1 for j in range(k)):
                allowed+=1
        assert total==8**k//2 and allowed==6**k//2
        counts.append((k,m,allowed,total))
    print('PASS: exhaustive restricted cut counts (triples, wires, allowed, total):')
    for row in counts: print(' ',*row)


if __name__=='__main__':
    check_gram(); check_transfer(); check_two_cut(); check_counts()
    print('All finite checks passed. Imported theorems and general asymptotics are not machine-verified.')
