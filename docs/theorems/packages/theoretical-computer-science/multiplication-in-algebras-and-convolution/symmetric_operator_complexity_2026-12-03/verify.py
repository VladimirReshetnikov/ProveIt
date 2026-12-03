#!/usr/bin/env python3
"""Exact regression tests for the Schur coordinate identities.
Schoolbook polynomial/matrix kernels are used deliberately for small tests.
The fast complexity proof is mathematical, not a timing claim about this file.
"""
from fractions import Fraction as F
from math import comb, factorial, prod, gamma
from itertools import product
from random import Random
from collections import Counter
import json

counts = Counter()
def check(condition, label):
    assert condition, label
    counts[label] += 1

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def conv(a,b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j] += x*y
    return out

def add(a,b):
    out = [F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): out[i]+=x
    for i,x in enumerate(b): out[i]+=x
    return out

def scale(a,c): return [x*c for x in a]

def peval(a,x):
    v=F(0)
    for c in reversed(a): v=v*x+c
    return v

def divlinear(a,x):
    """a=(X-x)q+r; coefficient order ascending."""
    if len(a)==1: return [F(0)],a[0]
    q=[F(0)]*(len(a)-1); q[-1]=a[-1]
    for i in range(len(q)-2,-1,-1): q[i]=a[i+1]+x*q[i+1]
    return q,a[0]+x*q[0]

def interpolation(nodes,values):
    """Exact Lagrange interpolation with schoolbook arithmetic."""
    p=[F(1)]
    for x in nodes:p=conv(p,[-x,1])
    q=[F(0)]*len(nodes)
    for x,v in zip(nodes,values):
        quot,rem=divlinear(p,x); assert rem==0
        q=add(q,scale(quot,v/peval(quot,x)))
    return q

def shifts(u,sign):
    m=len(u); a=[F(u[t],factorial(t)) for t in range(m)]
    b=[F(sign**j,factorial(j)) for j in range(m)]
    p=conv(a,b)
    return [p[l]*factorial(l) for l in range(m)]

def params(n,r,s):
    assert 0<=r<=n//2 and 0<=s<=n//2
    R=min(r,s); xi=[k*(n+1-k) for k in range(R+1)]
    A=[F(1,factorial(s-l)*factorial(r-l)) for l in range(R+1)]
    D=[F(factorial(s-k)*factorial(n-k-R),factorial(n-r-k)*factorial(R-k)) for k in range(R+1)]
    return R,xi,A,D

def fpoly(n,r,s,k):
    R=min(r,s)
    return conv([F((-1)**(k-j)*C(k,j)) for j in range(k+1)],
                [F(C(n-s-k,r-k-j)*C(s-k,j)) for j in range(R-k+1)])

def forward_weight(n,r,s,u):
    R,xi,A,D=params(n,r,s)
    y=[a*b for a,b in zip(A,shifts(u,-1))]
    # Q = y_0 N_0 + ... + y_R. Horner in reversed Newton order.
    q=[y[0]]
    for l in range(1,R+1): q=add(conv(q,[xi[l],-1]),[y[l]])
    return [c*peval(q,x) for c,x in zip(D,xi)]

def inverse_weight(n,r,s,v):
    R,xi,A,D=params(n,r,s)
    q=interpolation(xi,[F(x)/c for x,c in zip(v,D)])
    y=[F(0)]*(R+1)
    # Q at xi_R gives y_R, then divide by (xi_R-X).
    for l in range(R,0,-1):
        q,rem=divlinear(q,xi[l]); y[l]=rem; q=scale(q,-1)
    y[0]=q[0]
    return shifts([x/a for x,a in zip(y,A)],1)

def comps(n,d):
    if d==1:yield (n,);return
    for i in range(n+1):
        for tail in comps(n-i,d-1):yield (i,)+tail

def swap_alpha(alpha,row,col):
    out=[0]*4
    for i in range(2):
        for j in range(2):out[2*(i^row)+(j^col)]=alpha[2*i+j]
    return tuple(out)

def reduced(n,r,s):
    rr,ss=min(r,n-r),min(s,n-s)
    sr,sc=int(r>n-r),int(s>n-s)
    R=min(rr,ss)
    return rr,ss,sr,sc,[swap_alpha((n-rr-ss+t,ss-t,rr-t,t),sr,sc) for t in range(R+1)]

def forward(n,u):
    blocks=[[[F(0) for _ in range(n-2*k+1)] for _ in range(n-2*k+1)] for k in range(n//2+1)]
    for r,s in product(range(n+1),repeat=2):
        rr,ss,sr,sc,alphas=reduced(n,r,s)
        vals=forward_weight(n,rr,ss,[u[a] for a in alphas])
        for k,v in enumerate(vals):blocks[k][r-k][s-k]=v*(-1)**(k*(sr+sc))
    return blocks

def inverse(n,blocks):
    u={}
    for r,s in product(range(n+1),repeat=2):
        rr,ss,sr,sc,alphas=reduced(n,r,s)
        vals=[blocks[k][r-k][s-k]*(-1)**(k*(sr+sc)) for k in range(len(alphas))]
        for a,v in zip(alphas,inverse_weight(n,rr,ss,vals)): u[a]=v
    return u

def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def dense(n,u):
    words=list(product(range(2),repeat=n)); out=[]
    for row in words:
        out.append([])
        for col in words:
            cnt=[0]*4
            for i,j in zip(row,col):cnt[2*i+j]+=1
            out[-1].append(u[tuple(cnt)])
    return out

def pure(n,g):
    return {a:prod(F(x)**e for x,e in zip(g,a)) for a in comps(n,4)}

def symrep(n,k,g):
    a,b,c,d=map(F,g); m=n-2*k; det=a*d-b*c
    out=[[F(0)]*(m+1) for _ in range(m+1)]
    for j in range(m+1):
        p=[F(C(m-j,i))*a**(m-j-i)*c**i for i in range(m-j+1)]
        q=[F(C(j,i))*b**(j-i)*d**i for i in range(j+1)]
        for i,x in enumerate(conv(p,q)):out[i][j]=det**k*x
    return out

def trace_pair(n,u,v):
    return sum(x*v[(a[0],a[2],a[1],a[3])]*F(factorial(n),prod(factorial(t) for t in a)) for a,x in u.items())

def partitions(n,d,maxpart=None):
    if d==0:
        if n==0:yield ()
        return
    if maxpart is None:maxpart=n
    for j in range(min(maxpart,n),-1,-1):
        for tail in partitions(n-j,d-1,j):yield (j,)+tail

def weyl(lam):
    return prod(F(lam[i]-lam[j]+j-i,j-i) for i in range(len(lam)) for j in range(i+1,len(lam)))

def mixed_blocks(n,ds):
    for occ in comps(n,len(ds)):
        lists=[list(partitions(ni,di)) for ni,di in zip(occ,ds)]
        for part in product(*lists):yield prod(weyl(l) for l in part)

def rank_constant(ds,omega):
    L=sum(ds); P=sum(d*(d-1)//2 for d in ds); val=1/gamma(L+omega*P)
    for d in ds:
        val*=prod(gamma(1+(d-j)*omega/2)*gamma(1+j*omega/2) for j in range(1,d+1))
        val/=factorial(d)*gamma(1+omega/2)**d*prod((j-i)**omega for i in range(d) for j in range(i+1,d))
    return val

def run():
    rng=Random(20261203)
    for n in range(19):
        for r,s in product(range(n//2+1),repeat=2):
            R,xi,A,D=params(n,r,s)
            u=[F(rng.randint(-7,7),rng.randint(1,7)) for _ in range(R+1)]
            vals=forward_weight(n,r,s,u)
            for k in range(R+1):
                f=fpoly(n,r,s,k)
                check(vals[k]==sum(x*y for x,y in zip(f,u)),"weight coefficient identity")
                # f(1+w): use direct coefficient expansion, not Vandermonde formula.
                for l in range(R+1):
                    shifted=sum(f[t]*C(t,l) for t in range(l,R+1))
                    closed=C(s-k,l-k)*C(n-k-l,r-l) if l>=k else 0
                    newton=A[l]*D[k]*prod(xi[j]-xi[k] for j in range(l+1,R+1))
                    check(shifted==closed==newton,"Vandermonde/Newton factorization")
            check(inverse_weight(n,r,s,vals)==u,"inverse weight transform")
    for n in range(13):
        for _ in range(3):
            u={a:F(rng.randint(-5,5),rng.randint(1,5)) for a in comps(n,4)}
            check(inverse(n,forward(n,u))==u,"full round trip incl. swaps")
            g=[rng.randint(-3,3) for _ in range(4)]
            check(forward(n,pure(n,g))==[symrep(n,k,g) for k in range(n//2+1)],"pure-power representation")
    for n in range(6):
        for _ in range(3):
            u={a:F(rng.randint(-3,3)) for a in comps(n,4)}
            v={a:F(rng.randint(-3,3)) for a in comps(n,4)}
            w={a:F(rng.randint(-3,3)) for a in comps(n,4)}
            U,V,W=dense(n,u),dense(n,v),dense(n,w)
            z=inverse(n,[matmul(a,b) for a,b in zip(forward(n,u),forward(n,v))])
            Z=matmul(U,V)
            check(dense(n,z)==Z,"product matches dense operators")
            check(trace_pair(n,u,v)==sum(Z[i][i] for i in range(len(Z))),"trace Gram identity")
            zw=matmul(Z,W)
            check(trace_pair(n,z,w)==sum(zw[i][i] for i in range(len(zw))),"scalar triple trace")
    for ds in [(1,),(2,),(3,),(4,),(1,1),(1,2),(2,2),(1,2,3),(3,4)]:
        for n in range(11):
            bs=list(mixed_blocks(n,ds)); D=sum(d*d for d in ds)
            check(all(b.denominator==1 for b in bs),"integral Weyl dimensions")
            check(sum(b*b for b in bs)==comb(n+D-1,D-1),"mixed Weyl square sum")
        # omega=2 check against exact dimension asymptotics; numerical only.
        check(abs(rank_constant(ds,2)*factorial(sum(d*d for d in ds)-1)-1)<1e-10,"gamma constant omega=2 numeric")
    check(abs(rank_constant((2,),9/4)-2/13)<1e-13,"qubit constant numeric")
    print(json.dumps({"status":"all assertions passed","counts":dict(counts),"total":sum(counts.values()),"scope":"exact rational checks except gamma constants; no verification of upstream exponent or asymptotic running time"},indent=2))

if __name__=='__main__':run()
