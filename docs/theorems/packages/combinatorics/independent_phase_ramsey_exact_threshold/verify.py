#!/usr/bin/env python3
"""Exact finite checks for the independent-phase Euclidean Ramsey note.
Not a proof of the universal statements or of the imported classification.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json, random

P=1000003

def nodes(k):
    z=(0,)*k
    D=[z]+[tuple(s if j==i else 0 for j in range(k)) for i in range(k) for s in (-1,1)]
    return sorted({tuple(a+b for a,b in zip(u,v)) for u in D for v in D})

def directions(q):
    k=len(q); ids=[i for i,v in enumerate(q) if v]
    if not ids:
        return [tuple(int(j==i) for j in range(k)) for i in range(k)]
    if len(ids)==1:
        i=ids[0]
        return [tuple(int(j==i) for j in range(k))] if abs(q[i])==1 else []
    i,j=ids
    return [tuple(q[i] if a==i else -q[j] if a==j else 0 for a in range(k))]

def matrix_mod(S, xs, p=P):
    k=len(xs); m=len(S); pairs=[(i,j) for i in range(k) for j in range(i,k)]
    index={ij:a for a,ij in enumerate(pairs)}; rows=[]
    for q in nodes(k):
        lam=1
        for x,a in zip(xs,q): lam=lam*pow(x,a,p)%p
        v=[pow(lam,n,p) for n in S]
        d=[n*pow(lam,n-1,p)%p if n else 0 for n in S]
        for a in range(len(pairs)):
            r=[0]*(m*len(pairs)); r[a*m:(a+1)*m]=v; rows.append(r)
        for direction in directions(q):
            for i in range(k):
                r=[0]*(m*len(pairs))
                for j,c in enumerate(direction):
                    if c:
                        a=index[tuple(sorted((i,j)))]; r[a*m:(a+1)*m]=[(c*t)%p for t in d]
                rows.append(r)
    return rows

def rank_certificate(A,p=P):
    A=[r[:] for r in A]; idx=list(range(len(A))); rank=0; det=1; piv=[]
    for j in range(len(A[0])):
        k=next((k for k in range(rank,len(A)) if A[k][j]%p),None)
        if k is None: continue
        A[rank],A[k]=A[k],A[rank]; idx[rank],idx[k]=idx[k],idx[rank]
        # det of submatrix with rows in pivot order, columns in pivot order
        v=A[rank][j]%p; det=det*v%p; inv=pow(v,-1,p)
        A[rank]=[(a*inv)%p for a in A[rank]]
        for i in range(rank+1,len(A)):
            c=A[i][j]%p
            if c: A[i]=[(a-c*b)%p for a,b in zip(A[i],A[rank])]
        piv.append(j); rank+=1
        if rank==len(A): break
    return rank,idx[:rank],piv,det

def derivrow(S,t,j):
    row=[]
    for n in S:
        c=1
        for a in range(j): c*=n-a
        row.append(F(c)*t**(n-j) if c else F(0))
    return row

def solve(A,b):
    n=len(A); assert all(len(r)==n for r in A) and len(b)==n
    A=[[F(v) for v in row]+[F(y)] for row,y in zip(A,b)]
    for j in range(n):
        k=next(i for i in range(j,n) if A[i][j]); A[j],A[k]=A[k],A[j]
        v=A[j][j]; A[j]=[a/v for a in A[j]]
        for i in range(j+1,n):
            v=A[i][j]
            if v: A[i]=[a-v*b for a,b in zip(A[i],A[j])]
    x=[F(0)]*n
    for j in range(n-1,-1,-1): x[j]=A[j][-1]-sum(A[j][i]*x[i] for i in range(j+1,n))
    return x

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def exact_two_phase(S,x,y):
    S=sorted(S); m=len(S); assert m in (19,20)
    lam=sorted({x**q[0]*y**q[1] for q in nodes(2)}); assert len(lam)==13
    base=[derivrow(S,t,0) for t in lam]+[derivrow(S,F(1),1)]
    b0=[F(0)]*14
    Bpp=2
    for t in lam:
        if t!=1: Bpp*=1-t
    axes=[x,1/x,y,1/y]
    offrows=base+[derivrow(S,t,1) for t in axes]+[derivrow(S,F(1),2)]
    offrhs=b0+[0]*4+[Bpp]
    if m==20:
        assert F(3) not in lam
        offrows.append(derivrow(S,F(3),0)); offrhs.append(0)
    H=solve(offrows,offrhs)
    cross=[(x*y,1),(x/y,-1),(y/x,-1),(1/(x*y),1)]
    diags=[]; checks=[]
    for a in (x,y):
        rows=base+[derivrow(S,t,1) for t in (a,1/a)]
        rhs=b0+[0,0]
        for t,sgn in cross:
            rr=derivrow(S,t,1); rows.append(rr); rhs.append(sgn*dot(rr,H))
        v=solve(rows[:m],rhs[:m])
        checks.append(all(dot(r,v)==b for r,b in zip(rows,rhs)))
        diags.append(dot(derivrow(S,F(1),2),v)/Bpp)
    return checks,diags

def main():
    rows=[]
    for j in range(1,19):
        S=[n for n in range(20) if n!=j]
        r,I,J,d=rank_certificate(matrix_mod(S,[2,3])); assert r==57
        rows.append({'removed':j,'rank':r,'pivot_order_minor_mod_p':d})
        if j==1: witness={'rows_zero_based_in_pivot_order':I,'columns_zero_based':J,'det_mod_p':d}
    # Three illustrative symmetric sets; universal singularity is proved separately.
    sym=[]
    for exps in (list(range(1,10)),[1,2,3,4,6,9,10,13,17],[2,3,5,8,9,12,13,14,20]):
        S=sorted([0]+exps+[-i for i in exps]); r,*_=rank_certificate(matrix_mod(S,[2,3])); assert r==56
        sym.append({'S':S,'rank_mod_p':r})
    # Exact rational obstruction and collision signs, not floating point rank tests.
    collision=[]
    for S in [list(range(20)),list(range(19))+[22],[0,1,2,4,5,7,8,10,11,12,14,15,17,18,19,21,22,23,26,30]]:
        for d in (10,100,1000):
            check,diag=exact_two_phase(S,F(2)+F(1,d),F(2)); assert all(check)
            if d==1000: assert all(v<0 for v in diag)
            collision.append({'S':S,'epsilon':f'1/{d}','diagonal_H_at_1_approx':[float(v) for v in diag], 'both_negative_exact':all(v<0 for v in diag)})
    # Exact rational check of the nineteenth-point dichotomy at a specialization.
    cases=[]
    for S,expected in [(list(range(19)),True),([i for i in range(20) if i!=1],False)]:
        check,diag=exact_two_phase(S,F(5,2),F(2)); assert all(check)==expected
        cases.append({'S':S,'remaining_equations':check,'diagonal_H_at_1_approx':[float(v) for v in diag]})
    print(json.dumps({'prime':P,'interior_deletions':rows,'minor_for_deleting_1':witness,'symmetric_19_samples':sym,'collision_checks':collision,'exact_19_checks':cases},indent=2))
if __name__=='__main__': main()
