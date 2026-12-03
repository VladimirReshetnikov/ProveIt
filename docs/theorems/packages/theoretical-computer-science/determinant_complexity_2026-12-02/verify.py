#!/usr/bin/env python3
"""Exact modular identity checks, not a benchmark or a proof of the imported bounds."""
from random import Random
from itertools import permutations
import json
P=1009
rng=Random(20261202)

def add(a,b): return [(x+y)%P for x,y in zip(a,b)]
def scale(a,s): return [x*s%P for x in a]
def mul(a,b):
    d=len(a); c=[0]*d
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:d-i]):
                if y: c[i+j]=(c[i+j]+x*y)%P
    return c

def zero(d): return [0]*d
def one(d): return [1]+[0]*(d-1)
def const(v,d): return [v%P]+[0]*(d-1)
def shift(a,s,d): return ([0]*s+a+[0]*d)[:d]
def random_poly(n,d): return [rng.randrange(P) for _ in range(n)]+[0]*(d-n)
def mm(A,B):
    d=len(A[0][0]); C=[[zero(d) for _ in B[0]] for _ in A]
    for i,row in enumerate(A):
        for k,a in enumerate(row):
            for j,b in enumerate(B[k]): C[i][j]=add(C[i][j],mul(a,b))
    return C

def eye(n,d): return [[const(int(i==j),d) for j in range(n)] for i in range(n)]
def tr(A):
    s=zero(len(A[0][0]))
    for i in range(len(A)): s=add(s,A[i][i])
    return s

def det_dual(M,E):
    """det(M+epsilon E) in F_P[t]/(t^d)[epsilon]/(epsilon^2), by subset DP."""
    n=len(M); d=len(M[0][0]); states={0:(one(d),zero(d))}
    for i in range(n):
        nxt={}
        for mask,(v,w) in states.items():
            for j in range(n):
                if mask>>j&1: continue
                a,b=M[i][j],E[i][j]
                if not any(a) and not any(b): continue
                sign=(-1)**((mask>>(j+1)).bit_count())
                v1=scale(mul(v,a),sign)
                w1=scale(add(mul(w,a),mul(v,b)),sign)
                q=mask|(1<<j)
                old=nxt.get(q,(zero(d),zero(d)))
                nxt[q]=(add(old[0],v1),add(old[1],w1))
        states=nxt
    return states.get((1<<n)-1,(zero(d),zero(d)))

def gadget(m,d):
    r=d+1
    if d>=24:
        s=d//4+1; k=d-3*s; L=k//2+1; shifts=(s,s,s)
        assert k>=2*L-2 and 3*s<=d<4*s
    else:
        k=0; L=1; shifts=(1,1,d-2)
    A=[[random_poly(L,r) for _ in range(m)] for _ in range(m)]
    B=[[random_poly(L,r) for _ in range(m)] for _ in range(m)]
    C=[[random_poly(k+1,r) for _ in range(m)] for _ in range(m)]
    M=eye(3*m,r); E=[[zero(r) for _ in range(3*m)] for _ in range(3*m)]
    for i in range(m):
        for j in range(m):
            a=shift(A[i][j],shifts[0],r); b=shift(B[i][j],shifts[1],r); c=shift(C[i][j],shifts[2],r)
            M[i][m+j]=M[m+j][i]=a
            M[m+i][2*m+j]=M[2*m+j][m+i]=b
            E[2*m+i][j]=E[j][2*m+i]=c
    val,der=det_dual(M,E)
    target=2*tr(mm(mm(A,B),C))[k]%P
    assert der[d]==target,(m,d,der[d],target)
    return val,der,target

def trunc(A,r): return [[p[:r]+[0]*max(0,r-len(p)) for p in row] for row in A]
def inverse(M):
    n=len(M); d=len(M[0][0]); G=eye(n,1); r=1
    while r<d:
        q=min(2*r,d); F=trunc(M,q); G=trunc(G,q)
        MG=mm(F,G)
        T=[[add(const(2*int(i==j),q),scale(MG[i][j],-1)) for j in range(n)] for i in range(n)]
        G=mm(G,T); r=q
    return G

def diff(p): return [(i*p[i])%P for i in range(1,len(p))]+[0]
def integ(p): return [0]+[p[i-1]*pow(i,-1,P)%P for i in range(1,len(p))]
def exp_series(h):
    # Newton update as in the paper, with exact modular constants.
    g=[1]; r=1; d=len(h)
    while r<d:
        q=min(2*r,d); g=g+[0]*(q-r)
        gi=inverse([[g]])[0][0]
        logg=integ(mul(diff(g),gi))
        correction=add(one(q),add(h[:q],scale(logg,-1)))
        g=mul(g,correction); r=q
    return g

def det_series(M):
    G=inverse(M); n=len(M); d=len(M[0][0]); assert mm(M,G)==eye(n,d)
    h=integ(tr(mm(G,[[diff(p) for p in row] for row in M])))
    return exp_series(h)

def root(order):
    assert (P-1)%order==0
    for x in range(2,P):
        if pow(x,order,P)==1 and all(pow(x,k,P)!=1 for k in range(1,order)): return x
    raise AssertionError('no root')

def chirp(N):
    z=root(2*N); x=[rng.randrange(P) for _ in range(N)]; L=4*N
    a=[pow(z,j*j,P)*v%P for j,v in enumerate(x)]+[0]*(L-N)
    b=[pow(z,-(r*r),P) for r in range(-N+1,N)]+[0]*(L-(2*N-1))
    c=mul(a,b)
    for u in range(N):
        got=pow(z,u*u,P)*c[N-1+u]%P
        want=sum(pow(z,2*u*v,P)*x[v] for v in range(N))%P
        assert got==want

checks={'gadget_cases':0,'batch_cases':0,'newton_jacobi_cases':0,'chirp_cases':0}
for d in [3,4,5,6,7,11,17,23,24,25,31,40,64]:
    for m in [1,2]:
        a,b,t=gadget(m,d); checks['gadget_cases']+=1
        c,e,u=gadget(1,d); checks['gadget_cases']+=1
        assert add(mul(a,e),mul(b,c))[d]==(t+u)%P
        checks['batch_cases']+=1
for n in [1,2,3,4]:
    for d in [4,9,17]:
        M=eye(n,d)
        for i in range(n):
            for j in range(i,n):
                M[i][j]=M[j][i]=[int(i==j)]+[rng.randrange(P) for _ in range(d-1)]
        E=[[zero(d) for _ in range(n)] for _ in range(n)]
        got=det_series(M); want=det_dual(M,E)[0]
        assert got==want,(n,d,got,want)
        checks['newton_jacobi_cases']+=1
for N in [2,3,4,6,7,8,9,12,14,18,21,24]:
    chirp(N); checks['chirp_cases']+=1
print(json.dumps({'status':'PASS','field_prime':P,'seed':20261202,'checks':checks,'limitations':'Finite exact identity checks only; no imported bounds or asymptotic algorithms verified.'},indent=2))
