#!/usr/bin/env python3
"""Exact, independent finite regression checks. Standard library only."""
from fractions import Fraction as Q
from itertools import product, permutations
from functools import lru_cache
from random import Random
from math import prod
import json


def permanent(a):
    n=len(a)
    return sum(prod(a[i][j] for i,j in enumerate(s)) for s in permutations(range(n)))


def partition(p, alpha, sign=1):
    n=len(p)
    @lru_cache(None)
    def z(L,R):
        if not L or not R: return Q(1)
        i=L[0]; L=L[1:]
        return z(L,R)+sum(sign*alpha**2*p[i][j]*z(L,tuple(k for k in R if k!=j)) for j in R)
    return z


def ensemble_moments(p,alpha,sign):
    n=len(p); N=2*n
    masks=range(1<<N)
    sums=[Q(0) for _ in masks]
    means=[Q(0)]*N
    count=0
    for coins in product((-1,1),repeat=n*n):
        ds=[Q(1)]*N
        for i in range(n):
            for j in range(n):
                x=coins[i*n+j]
                ds[i]+=alpha*x*p[i][j]
                ds[n+j]+=sign*alpha*x
        assert all(1-n*alpha<=x<=1+n*alpha for x in ds)
        for k,x in enumerate(ds): means[k]+=x
        values=[Q(1)]*(1<<N)
        for mask in range(1,1<<N):
            b=mask&-mask; v=b.bit_length()-1
            values[mask]=values[mask^b]*ds[v]
        for k,x in enumerate(values): sums[k]+=x
        count+=1
    assert all(x==count for x in means)
    return [x/count for x in sums]


def approx(p,alpha,eps,sign=1):
    n=len(p); rho=Q(1,16*n); c=1 if sign==1 else 4
    d=0
    while 2*n*(c*rho)**(d+1)>eps/2: d+=1
    nodes=0
    def r(L,R,v,depth):
        nonlocal nodes
        nodes+=1
        if not depth:return Q(1)
        if v<n:
            l=tuple(i for i in L if i!=v)
            return 1+sum(sign*alpha**2*p[v][j]/r(l,R,n+j,depth-1) for j in R)
        j=v-n; rr=tuple(k for k in R if k!=j)
        return 1+sum(sign*alpha**2*p[i][j]/r(L,rr,i,depth-1) for i in L)
    L=R=tuple(range(n)); out=Q(1)
    h=1/r(L,R,0,d)
    for v in range(2*n):
        out*=r(L,R,v,d)
        if v<n:L=tuple(i for i in L if i!=v)
        else:R=tuple(j for j in R if j!=v-n)
    return out,h,d,nodes


def solve_consistent(A,b):
    """RREF over Q, with free variables zero; consistent systems only."""
    M=[list(map(Q,r))+[Q(y)] for r,y in zip(A,b)]
    cols=len(A[0]); i=0; pivots=[]
    for j in range(cols):
        pivot=next((k for k in range(i,len(M)) if M[k][j]),None)
        if pivot is None: continue
        M[i],M[pivot]=M[pivot],M[i]
        u=M[i][j]; M[i]=[x/u for x in M[i]]
        for k in range(len(M)):
            if k!=i and M[k][j]:
                u=M[k][j]; M[k]=[x-u*y for x,y in zip(M[k],M[i])]
        pivots.append(j); i+=1
        if i==len(M):break
    assert all(any(row[:-1]) or row[-1]==0 for row in M)
    x=[Q(0)]*cols
    for i,j in enumerate(pivots):x[j]=M[i][-1]
    assert all(sum(a*v for a,v in zip(row,x))==y for row,y in zip(A,b))
    return x


def h_oracle(p,alpha,sign=1):
    n=len(p); z=partition(p,alpha,sign); inds=tuple(range(n))
    return z(inds[1:],inds)/z(inds,inds)


def move_vertex_to_first_left(p,v):
    n=len(p)
    if v>=n:
        p=[list(x) for x in zip(*p)];v-=n
    return [p[v]]+[p[i] for i in range(n) if i!=v]


def recover_ratio(p,alpha,D,v,sign):
    n=len(p); nodes=[Q(1,3)+Q(j,12*n) for j in range(2*n+1)]
    mat=[];rhs=[]
    for t in nodes:
        pp=[[t if i in D or n+j in D else p[i][j] for j in range(n)] for i in range(n)]
        y=h_oracle(move_vertex_to_first_left(pp,v),alpha,sign)
        mat.append([t**j for j in range(n+1)]+[-y*t**j for j in range(1,n+1)])
        rhs.append(y)
    return solve_consistent(mat,rhs)[0]


def rank_one_check():
    # Dense rank-one directions (not merely diagonal).
    base=[[Q(3),Q(1)],[Q(1),Q(4)]]
    uv=[([1,2],[2,-1]),([2,1],[1,3]),([1,-1],[1,2])]
    def det(xs):
        a=[[base[i][j]+sum(x*u[i]*v[j] for x,(u,v) in zip(xs,uv)) for j in range(2)] for i in range(2)]
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    assert sum(det(xs) for xs in product((-1,3),repeat=3))/8==det((1,1,1))


def main():
    rng=Random(20261202)
    cases={"rank_one_dense":0,"all_principal_minors":0,"sign_outcomes":0,"fptas_checks":0,"fixed_local_interpolation":0,"single_query_decoding":0,"precision_interpolation":0}
    rank_one_check();cases['rank_one_dense']=1
    for n in (1,2,3):
        p=[[Q(rng.randrange(1,10),10) for j in range(n)] for i in range(n)]
        alpha=Q(1,4*n)
        for sign in (1,-1):
            moments=ensemble_moments(p,alpha,sign)
            z=partition(p,alpha,sign)
            for mask,m in enumerate(moments):
                L=tuple(i for i in range(n) if mask>>i&1)
                R=tuple(j for j in range(n) if mask>>(n+j)&1)
                assert m==z(L,R)
                cases['all_principal_minors']+=1
            cases['sign_outcomes']+=2**(n*n)
    maxdepth=0;maxnodes=0
    for n in range(2,8):
        for trial in range(3):
            p=[[Q(rng.randrange(0,17),16) for j in range(n)] for i in range(n)]
            alpha=Q(1,4*n); full=tuple(range(n))
            for sign in (1,-1):
                z=partition(p,alpha,sign); exact=z(full,full); h=z(full[1:],full)/exact
                for eps in (Q(1,10),Q(1,1000),Q(1,1000000),Q(1,100000000)):
                    y,hh,d,nodes=approx(p,alpha,eps,sign)
                    assert abs(y/exact-1)<=eps and abs(hh/h-1)<=eps
                    maxdepth=max(d,maxdepth);maxnodes=max(nodes,maxnodes)
                    cases['fptas_checks']+=2
    for n in range(2,5):
        p=[[Q(rng.randrange(5,14),20) for j in range(n)] for i in range(n)]
        alpha=Q(1,4*n); inds=tuple(range(n))
        for sign in (1,-1):
            z=partition(p,alpha,sign); L=R=inds; D=set(); reconstructed=Q(1)
            ordering=list(range(2*n));rng.shuffle(ordering)
            for v in ordering:
                nxtL=tuple(i for i in L if i!=v);nxtR=tuple(j for j in R if n+j!=v)
                r=recover_ratio(p,alpha,D,v,sign)
                assert r==z(nxtL,nxtR)/z(L,R)
                reconstructed/=r; L,R=nxtL,nxtR;D.add(v)
                cases['fixed_local_interpolation']+=1
            assert reconstructed==z(inds,inds)
    for n in (1,2,3,4):
        matrices=product((0,1),repeat=n*n) if n<=3 else ([rng.randrange(2) for _ in range(n*n)] for _ in range(24))
        for flat in matrices:
            A=[list(flat[i*n:(i+1)*n]) for i in range(n)]
            alpha=Q(1,4*n); D=16*n*n; K=(2*D)**n; B=4*K; inds=tuple(range(n))
            p=[[Q(1,2)+Q(a,B) for a in row] for row in A]
            F=partition(p,alpha)(inds,inds)
            T=F*K*B**n
            assert T.denominator==1 and (T.numerator%B)==2**n*permanent(A)
            cases['single_query_decoding']+=1
            # Check several exact rational interpolation instances, including rounding.
            if cases['single_query_decoding']%19==0:
                K0=(8*n*D)**n; vals=[]; Vand=[]
                for j in range(n+1):
                    t=Q(j,8*n); pp=[[Q(1,2)+t*a for a in row] for row in A]
                    f=partition(pp,alpha)(inds,inds)
                    perturbed=f+Q(1,8*K0)
                    recovered=Q(round(perturbed*K0),K0)
                    assert recovered==f
                    vals.append(recovered);Vand.append([t**k for k in range(n+1)])
                cs=solve_consistent(Vand,vals)
                assert cs[-1]*D**n==permanent(A)
                cases['precision_interpolation']+=1
    print(json.dumps({"status":"PASS","seed":20261202,"counts":cases,"maximum_recursion_depth":maxdepth,"maximum_recursion_nodes_in_one_run":maxnodes,"scope":"Finite exact-rational tests only; imported circuit lower bound and asymptotic proofs not verified by these tests."},indent=2))

if __name__=='__main__':main()
