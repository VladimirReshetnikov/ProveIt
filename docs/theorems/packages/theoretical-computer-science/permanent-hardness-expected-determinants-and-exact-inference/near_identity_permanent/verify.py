#!/usr/bin/env python3
"""Exact rational regression checks for the four-vertex permanent reduction.
No third-party packages. Not a proof of the imported lower bound.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd, isqrt, lcm
import random

H = [[0,1,0,-1],[1,0,-1,0],[0,-1,0,1],[-1,0,1,0]]

def permanent_integer(A):
    n = len(A)
    dp = [0] * (1 << n)
    dp[0] = 1
    full = (1 << n)-1
    for mask in range(full):
        v = dp[mask]
        if not v:
            continue
        i = mask.bit_count()
        rem = full ^ mask
        while rem:
            bit = rem & -rem
            j = bit.bit_length()-1
            dp[mask | bit] += v*A[i][j]
            rem ^= bit
    return dp[full]

def permanent(A):
    den = lcm(*(Q(x).denominator for row in A for x in row))
    I = [[int(Q(x)*den) for x in row] for row in A]
    return Q(permanent_integer(I), den**len(A))

def parameters(n, h, e=0):
    N = 2*n+4+e
    r = Q(1,2**h)
    d = 1-r
    b = r/(N-1)
    lam = b/(2*(n*n+1))
    return N,r,d,b,lam

def balanced(X,t,h,e=0):
    n=len(X); m=2*n
    N,r,d,b,lam=parameters(n,h,e)
    E=[[Q(0) for _ in range(N)] for _ in range(N)]
    for i in range(n):
        for j in range(n):
            E[i][n+j]=E[n+j][i]=Q(X[i][j])
    sums=[sum(row) for row in E[:m]]
    S=sum(sums)
    for i,si in enumerate(sums):
        E[i][m]=E[m][i]=-si
    E[m][m+1]=E[m+1][m]=S/2
    E[m][m+2]=E[m+2][m]=S/2
    E[m+1][m+2]=E[m+2][m+1]=-S/2
    for i in range(4):
        for j in range(4):
            E[m+i][m+j]+=t*H[i][j]
    assert all(sum(row)==0 for row in E)
    assert all(E[i][i]==0 for i in range(N))
    assert all(abs(x)<=n*n+1 for row in E for x in row)
    B=[[ (d if i==j else b)+lam*E[i][j] for j in range(N)] for i in range(N)]
    assert all(sum(row)==1 for row in B)
    assert all(B[i][j]==B[j][i] for i in range(N) for j in range(N))
    assert all(B[i][i]==d for i in range(N))
    assert all(b/2<=B[i][j]<=3*b/2 for i in range(N) for j in range(N) if i!=j)
    return B

def check_reduction(X,h,e=0):
    n=len(X); m=2*n; D=m+4
    N,r,d,b,lam=parameters(n,h,e)
    L=D*(h+1+3*(N-1).bit_length())+3*m+10
    W=Q(4**4*m**m*2**(m+4),factorial(4)*factorial(m))
    assert Q(1,2**L)<=lam**D*d**e/(2*W)
    T=Q(0); T_rounded=Q(0); T_worst=Q(0)
    factor=Q(4**4*m**m,factorial(4)*factorial(m))
    for k in range(5):
        for j in range(m+1):
            z=Q(j,m); t=Q(k,4)
            B=balanced([[z*x for x in row] for row in X],t,h,e)
            p=permanent(B)
            assert d**N<=p<=d**N*(1+18*r*r)
            coeff=factor*((-1)**(4-k+m-j))*comb(4,k)*comb(m,j)
            T+=coeff*p
            # Floor to a dyadic with absolute error < 2^-L.
            rounded=Q((p*2**L).__floor__(),2**L)
            T_rounded+=coeff*rounded
            # Maximal adversarial absolute error, aligned with each weight.
            worst=p+(Q(1,2**L) if coeff>0 else -Q(1,2**L))
            T_worst+=coeff*worst
    scale=4*lam**D*d**e
    target=permanent_integer(X)
    assert T/scale==target**2
    assert abs(T_rounded/scale-target**2)<=Q(1,8)
    assert abs(T_worst/scale-target**2)<=Q(1,8)
    for v in (T_rounded,T_worst):
        recovered=(v/scale+Q(1,2)).__floor__()
        assert isqrt(recovered)==target
    return 5*(m+1), L

def poly_mul(a,b,n):
    c=[Q(0)]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=n: c[i+j]+=x*y
    return c

def check_root(p):
    n=len(p)-1
    q=poly_mul(p,p,n); q[0]-=1
    power=[Q(1)]+[Q(0)]*n
    s=power[:]; coefficient=Q(1)
    for j in range(1,n+1):
        power=poly_mul(power,q,n)
        coefficient*= (Q(1,2)-(j-1))/j
        s=[x+coefficient*y for x,y in zip(s,power)]
    assert s==p

def main():
    assert permanent_integer(H)==4
    assert all(sum(row)==0 for row in H)
    rng=random.Random(20261201)
    cases=0; queries=0; max_bits=0
    for n in [1,2]:
        for bits in product((0,1),repeat=n*n):
            X=[list(bits[i*n:(i+1)*n]) for i in range(n)]
            for e in [0,1]:
                q,L=check_reduction(X,3 if e==0 else 2*n+5,e)
                cases+=1;queries+=q;max_bits=max(max_bits,L)
    for n in [3,4]:
        for e in [0,1]:
            X=[[rng.randrange(2) for _ in range(n)] for _ in range(n)]
            q,L=check_reduction(X,2*n+4+e,e)
            cases+=1;queries+=q;max_bits=max(max_bits,L)
    signed=0
    for n in range(1,5):
        for e in [0,1]:
            for _ in range(5):
                X=[[Q(rng.randint(-5,5),5) for _ in range(n)] for _ in range(n)]
                t=Q(rng.randint(-5,5),5)
                B=balanced(X,t,2*n+4+e,e)
                N,r,d,b,lam=parameters(n,2*n+4+e,e)
                p=permanent(B)
                assert d**N<=p<=d**N*(1+18*r*r)
                signed+=1
    roots=0
    for n in range(1,16):
        for _ in range(5):
            check_root([Q(1)]+[Q(rng.randint(-9,9),rng.randint(1,9)) for _ in range(n)])
            roots+=1
    print('PASS signed auxiliary block: permanent = 4, row sums = 0')
    print(f'PASS {cases} 0-1 input reductions, {queries} legal exact oracle evaluations')
    print(f'PASS {cases} dyadic-rounded and adversarial-error reconstructions; max L={max_bits} bits')
    print(f'PASS {signed} signed rational cube tests: positivity, normalization, constant approximation')
    print(f'PASS {roots} truncated formal square root identities')
    print('All assertions passed. Finite checks only; no proof of upstream circuit lower bounds.')

if __name__=='__main__':
    main()
