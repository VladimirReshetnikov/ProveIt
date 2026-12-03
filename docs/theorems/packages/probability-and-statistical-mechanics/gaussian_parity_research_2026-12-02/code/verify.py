#!/usr/bin/env python3
"""Exact finite regression tests; not a proof of the asymptotic theorems."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, comb, prod
import random, json
from pathlib import Path


def permanent(A):
    n=len(A)
    return sum((prod(A[i][p[i]] for i in range(n)) for p in permutations(range(n))),Q(0))


def df(k):
    return prod(range(k,0,-2))  # (-1)!! = 1


def compositions(k,m):
    if m==1:
        yield (k,)
    else:
        for i in range(k+1):
            for z in compositions(k-i,m-1):
                yield (i,)+z


def graph_coefficient(A,k):
    """p_k(A)/(2/pi)^n, computed by enumerating multiplicity matrices."""
    n=len(A)
    out=Q(0)
    for m in compositions(k,n*n):
        r=[sum(m[i*n:(i+1)*n]) for i in range(n)]
        c=[sum(m[j::n]) for j in range(n)]
        if not all(x%2 for x in r+c): continue
        coeff=Q(prod(df(x-2) for x in r+c),prod(factorial(x) for x in m))
        out += coeff*prod(A[i][j]**m[i*n+j] for i in range(n) for j in range(n))
    return out


def word_coefficient(A,k):
    """Independent tensor-word enumeration of the same normalized coefficient."""
    n=len(A)
    words=[]
    for w in product(range(n),repeat=k):
        c=[w.count(i) for i in range(n)]
        if all(x%2 for x in c): words.append((w,prod(df(x-2) for x in c)))
    return sum((a*b*prod(A[i][j] for i,j in zip(u,v)) for u,a in words for v,b in words),Q(0))/factorial(k)


def arcsin_coef(k):
    if k%2==0: return Q(0)
    j=(k-1)//2
    return Q(comb(2*j,j),4**j*(2*j+1))


def diag_expected(diag,k):
    n=len(diag)
    return sum((prod(arcsin_coef(j)*a**j for j,a in zip(js,diag)) for js in compositions(k,n)),Q(0))


def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def matmul(A,B): return [[sum((a*b for a,b in zip(row,col)),Q(0)) for col in zip(*B)] for row in A]
def householder(v):
    d=sum(x*x for x in v)
    assert d
    return [[Q(i==j)-Q(2*v[i]*v[j],d) for j in range(len(v))] for i in range(len(v))]


def occupation_check(T):
    n=len(T[0]); C=T[:n]
    assert matmul(list(map(list,zip(*T))),T)==eye(n)
    p=permanent(C); D=1-p*p
    mass=Q(0); good=Q(0); EN=[Q(0)]*(2*n); EC=[Q(0)]*(2*n)
    perms=list(permutations(range(n)))
    for w in product(range(2*n),repeat=n):
        amplitude=sum((prod(T[i][j] for i,j in zip(w,s)) for s in perms),Q(0))
        prob=amplitude**2/factorial(n)
        mass+=prob
        if sorted(w)==list(range(n)): good+=prob
        for i in set(w):
            k=w.count(i); EN[i]+=prob*k; EC[i]+=prob*comb(k,2)
    assert mass==1 and good==p*p
    for i,row in enumerate(T):
        assert EN[i]==sum(x*x for x in row)
        assert EC[i]==2*sum((row[j]**2*row[k]**2 for j in range(n) for k in range(j+1,n)),Q(0))
    K=2*n+comb(n,2)
    assert sum(EN[n:])<=n*D
    assert sum(EC[:n])<=comb(n,2)*D
    assert sum(1-sum(x**4 for x in row) for row in C)<=K*D
    near=False
    if K*D<Q(1,2):
        near=True
        idx=[max(range(n),key=lambda j:abs(row[j])) for row in C]
        assert len(set(idx))==n
        assert all(row[j]**2>Q(1,2) for row,j in zip(C,idx))
        dist=sum(sum((x-(1 if row[j]>0 else -1) if k==j else x)**2 for k,x in enumerate(row)) for row,j in zip(C,idx))
        assert dist<=2*K*D
    return near


def main():
    rng=random.Random(20261202)
    report={"graph_tensor_checks":0,"leading_permanent_checks":0,"diagonal_arcsine_checks":0,"occupation_checks":0,"near_equality_checks":0,"finite_difference_checks":0,"precision_bound_checks":0}
    for n in (1,2,3):
        for _ in range(3):
            A=[[Q(rng.randint(-3,4),5) for j in range(n)] for i in range(n)]
            assert graph_coefficient(A,n)==permanent(A)
            report['leading_permanent_checks']+=1
            for k in (n,n+1,n+2):
                assert graph_coefficient(A,k)==word_coefficient(A,k)
                report['graph_tensor_checks']+=1
        diag=[Q(i+1,n+2) for i in range(n)]
        A=[[diag[i] if i==j else Q(0) for j in range(n)] for i in range(n)]
        for k in range(n,n+5):
            assert graph_coefficient(A,k)==diag_expected(diag,k)
            report['diagonal_arcsine_checks']+=1
    for n in (1,2,3,4):
        for _ in range(2):
            U=eye(2*n)
            for _ in range(3):
                v=[rng.randint(-3,3) for i in range(2*n)]
                if any(v): U=matmul(U,householder(v))
            report['near_equality_checks']+=occupation_check([row[:n] for row in U])
            report['occupation_checks']+=1
        U=eye(2*n)
        # Rational, tiny rotations mixing the first label and the last label.
        z=Q(1,100*n); a=(1-z*z)/(1+z*z); b=2*z/(1+z*z)
        U[0][0]=a; U[0][-1]=-b; U[-1][0]=b; U[-1][-1]=a
        report['near_equality_checks']+=occupation_check([row[:n] for row in U])
        report['occupation_checks']+=1
    for n in range(2,8):
        for _ in range(3):
            A=[[rng.randrange(2) for _ in range(n)] for _ in range(n)]
            vals=[permanent([[1+Q(j,n)*x for x in row] for row in A]) for j in range(n+1)]
            out=Q(n**n,factorial(n))*sum((-1)**(n-j)*comb(n,j)*g for j,g in enumerate(vals))
            assert out==permanent(A)
            report['finite_difference_checks']+=1
    for n in range(2,101):
        L=10*n*(2*n-1).bit_length(); t=Q(1,2**L)
        assert 2**n*(2*n)**(n+2)*t*t<=t
        assert factorial(n)*n*2**(n-1)*t<Q(1,8)
        assert (2*n)**n*2*t<Q(1,4)
        report['precision_bound_checks']+=1
    report['status']='PASS'
    report['scope']='Finite exact rational checks; no claim of proof-assistant verification or external review.'
    dst=Path(__file__).resolve().parent.parent/'verification'/'checks.json'
    dst.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
