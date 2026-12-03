#!/usr/bin/env python3
"""Exact finite algebraic checks for the paper; no third-party dependencies.
These checks illustrate the general proof, not a substitute for it.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import log, exp, sqrt
from random import Random


def det(a):
    n = len(a)
    if n == 0:
        return 1
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
               * prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def replace_row(a, i, b):
    return [list(b) if k == i else list(row) for k,row in enumerate(a)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def is_coordinate(b):
    return sum(x*x for x in b) == 1


def check_exchange():
    rng = Random(6102)
    matrices = [[[2,3],[3,5]]]
    for n in range(2,6):
        for _ in range(50):
            a = eye(n)
            for _ in range(7):
                i,j = rng.sample(range(n),2)
                k = rng.choice([-3,-2,-1,1,2,3])
                a[i] = [x+k*y for x,y in zip(a[i],a[j])]
            matrices.append(a)
    rows = 0
    for a in matrices:
        n = len(a)
        d = det(a)
        assert abs(d)==1
        for i,b in enumerate(a):
            ds = [det(replace_row(a,i,e)) for e in eye(n)]
            assert sum(x*y for x,y in zip(b,ds)) == d
            if not is_coordinate(b):
                assert any(x != 0 and y != 0 for x,y in zip(b,ds))
                rows += 1
    a=matrices[0]
    assert all(abs(det(replace_row(a,i,e))) > 1 for i in range(2) for e in eye(2))
    print(f'Exchange identity: {len(matrices)} unimodular matrices, {rows} noncoordinate rows.')
    print('The matrix [[2,3],[3,5]] has no coordinate replacement of determinant +/-1; real-independent replacements matter.')


def check_lattice_gap():
    count=0
    for ds in [(1,1),(1,16),(16,1),(1,2,8),(8,1,3),(4,4,1,9)]:
        n=len(ds); kappa=F(max(ds),min(ds))
        for b in product(range(-6,7), repeat=n):
            qb=sum(d*x*x for d,x in zip(ds,b))
            for j,dj in enumerate(ds):
                if b[j]<=0 or qb>9*dj: continue
                e=eye(n)[j]
                if list(b)==e: continue
                qm=sum(d*(x-y)**2 for d,x,y in zip(ds,b,e))
                qp=sum(d*(x+y)**2 for d,x,y in zip(ds,b,e))
                assert qb-dj>=qm>0
                assert qm<=qp<=16*dj
                assert F(qm,qp)>=F(sum((x-y)**2 for x,y in zip(b,e)),16)/kappa
                count+=1
    print(f'Integer comparison margin and r bound: {count} exact short-row tests.')


def mat_add(a,b): return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def scale(c,a): return [[c*x for x in row] for row in a]
def mat_sub(a,b): return mat_add(a,scale(-1,b))
def psd2(a): return a[0][0]>=0 and a[1][1]>=0 and det(a)>=0


def check_mixtures():
    count=0
    for m in [2,3,4,5,6]:
        # t = 1/k^(m-1), eta = 1/k^m gives eta=t^(m/(m-1)) exactly.
        for k in [4,5,10,20]:
            t=F(1,k**(m-1)); eta=F(1,k**m)
            c=scale(1-2*t,eye(2))
            for s in [eye(2),[[1+t*t,t],[t,1]]]:
                r=scale(1/eta,mat_sub(s,scale(1-eta,c)))
                assert mat_add(scale(1-eta,c),scale(eta,r))==s
                assert psd2(mat_sub(r,scale(F(3,4)*t/eta,eye(2))))
                assert psd2(mat_sub(scale(5*t/eta,eye(2)),r))
                assert psd2(mat_sub(s,scale(F(1,2),eye(2))))
                assert t**m*eta**(1-m)==1
                count+=1
    print(f'Finite-moment hard-mixture covariances, positivity and moment scaling: {count} exact checks.')
    for j in range(2,101):
        t=2.0**(-j); eta=t/log(exp(1)/t)
        upper=(1-1/64)**(-.5)+eta*exp(20*log(exp(1)/t)/256)
        assert upper<2
        assert eta<=t
    print('Subgaussian rare-mixture exponential-moment upper bound: 99 numerical checks.')


def check_constants():
    for n in [2,3,4,10,100,10000]:
        for delta in [1/8,1/100,1e-8]:
            x=delta/(112*n*n)
            # majorant for theta, using expm1 for numerical stability
            from math import expm1,log1p
            assert 7*n*expm1(n*log1p(4*x))<=delta/2
    for x in [8192,8193,10000,1000000]:
        assert log(64*exp(1)*x)<=x/256
    print('Theta-series and coarse-oracle constant majorants checked.')

if __name__=='__main__':
    check_exchange(); check_lattice_gap(); check_mixtures(); check_constants()
    print('All checks passed. Finite tests do not verify the general theorem.')
