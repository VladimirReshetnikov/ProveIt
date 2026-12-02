#!/usr/bin/env python3
"""Exact rational spot checks for translation, zero pinning, rational recovery,
Taylor recovery, and the full-grid softening construction. No floating point.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod
import json


def grid_Z(z,b,pin=None):
    L=len(z); pin=pin or {}; states=list(product((0,1),repeat=L))
    horizontal={s:sum(s[j]*s[j+1] for j in range(L-1)) for s in states}
    trans={(s,t):b**sum(a*c for a,c in zip(s,t)) for s in states for t in states}
    d=None
    for i,row in enumerate(z):
        w={s:(b**horizontal[s]*prod(row[j] for j in range(L) if s[j]))
           if all(s[j]==pin.get((i,j),s[j]) for j in range(L)) else F(0) for s in states}
        if d is None:d=w
        else:d={s:w[s]*sum(d[t]*trans[t,s] for t in states) if w[s] else F(0) for s in states}
    return sum(d.values())

def marginal(z,b,v):return grid_Z(z,b,{v:1})/grid_Z(z,b)

def solve(A,rhs):
    """Return any solution, setting free coordinates to zero."""
    M=[[F(x) for x in row]+[F(y)] for row,y in zip(A,rhs)]
    n=len(A[0]);row=0;piv=[]
    for j in range(n):
        k=next((k for k in range(row,len(M)) if M[k][j]),None)
        if k is None:continue
        M[row],M[k]=M[k],M[row];q=M[row][j];M[row]=[x/q for x in M[row]]
        for k in range(len(M)):
            if k!=row and M[k][j]:
                q=M[k][j];M[k]=[a-q*b for a,b in zip(M[k],M[row])]
        piv.append(j);row+=1
        if row==len(M):break
    for r in M[row:]:assert any(r[:-1]) or r[-1]==0
    x=[F(0)]*n
    for i,j in enumerate(piv):x[j]=M[i][-1]
    return x

def sample_recover(values,D):
    A=[];rhs=[]
    for t,f in values:
        T=[t**i for i in range(D+1)]
        A.append(T+[-f*x for x in T]);rhs.append(0)
    A.append([0]*(D+1)+[1]+[0]*D);rhs.append(1)
    return solve(A,rhs)[0]

def verify_center():
    L=4;ell=2;N=L*L;center=(1,1);b=F(7,6)
    small=[[F(2,3),F(5,4)],[F(3,5),F(9,8)]]
    initial=grid_Z(small,b);tel=F(1);out=[]
    for i,j in product(range(ell),repeat=2):
        v=(i,j);y=[[F(0) for _ in range(L)]for _ in range(L)]
        for a,c in product(range(ell),repeat=2):y[a+center[0]-i][c+center[1]-j]=small[a][c]
        direct=marginal(small,b,v);padded=marginal(y,b,center);assert direct==padded
        vals=[]
        for k in range(1,2*N+2):
            t=1-F(k,1000)
            w=[[(1-t)*y[a][c]+t for c in range(L)]for a in range(L)]
            vals.append((t,marginal(w,b,center)))
        got=sample_recover(vals,N);assert got==direct
        tel/=1-got;small[i][j]=0
        out.append({'vertex':[i,j],'marginal':str(got),'samples':len(vals)})
    assert tel==initial
    return {'grid_side':L,'small_side':ell,'coupling':str(b),'queries':out,'partition':str(tel)}

def pmul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def verify_jet():
    L=2;D=L*L;b=F(3,2);u=[F(1)]*D;x=[F(3,2),F(2,3),F(5,4),F(1,7)]
    E=[(0,1),(0,2),(1,3),(2,3)]
    P=[F(0)]*(D+1);Q=P.copy()
    for bits in product((0,1),repeat=D):
        f=[b**sum(bits[i]*bits[j] for i,j in E)]
        for i,bit in enumerate(bits):
            if bit:f=pmul(f,[u[i],x[i]-u[i]])
        for i,a in enumerate(f):
            Q[i]+=a
            if bits[0]:P[i]+=a
    c=[]
    for k in range(2*D+1):
        c.append(((P[k] if k<=D else 0)-sum(Q[i]*c[k-i] for i in range(1,min(D,k)+1)))/Q[0])
    A=[];rhs=[]
    for k in range(2*D+1):
        A.append([int(i==k) for i in range(D+1)]+[-c[k-i] if k>=i else 0 for i in range(D+1)]);rhs.append(0)
    A.append([0]*(D+1)+[1]*(D+1));rhs.append(1)
    v=solve(A,rhs);got=sum(v[:D+1]);assert got==sum(P)/sum(Q)
    return {'degree_bound':D,'Taylor_order':2*D,'recovered_marginal':str(got)}

def verify_soft_grid():
    hard=[[F(2),F(-1)],[F(3),F(1,2)]];b=F(7,6);r=(b+1)/b;A=1-b**-2
    soft=[[F(0)]*3 for _ in range(3)]
    for i,j in product(range(2),repeat=2):soft[2*i][2*j]=hard[i][j]*r**2
    for i,j in product(range(3),repeat=2):
        if (i+j)%2:soft[i][j]=-b**-2
    value=grid_Z(soft,b);expected=A**4*grid_Z(hard,F(0))
    assert value==expected
    return {'hard_side':2,'soft_side':3,'coupling':str(b),'soft_value':str(value),'scalar_times_hard_value':str(expected)}

if __name__=='__main__':
    print(json.dumps({'center':verify_center(),'Taylor':verify_jet(),'soft_grid':verify_soft_grid()},indent=2))
