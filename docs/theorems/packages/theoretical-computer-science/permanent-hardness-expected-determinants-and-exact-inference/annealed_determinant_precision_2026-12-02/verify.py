#!/usr/bin/env python3
"""Exact reference checks; standard library only. Not a fast MM implementation."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from random import Random
import json


def local_terms(w):
    n, m = len(w), len(w[0])
    r = [sum(row) for row in w]
    c = [sum(w[i][j] for i in range(n)) for j in range(m)]
    r2 = [sum(x*x for x in row) for row in w]
    c2 = [sum(w[i][j]**2 for i in range(n)) for j in range(m)]
    s = [[r[i]+c[j]-w[i][j] for j in range(m)] for i in range(n)]
    t = [[w[i][j]*s[i][j] for j in range(m)] for i in range(n)]
    rt = [sum(row) for row in t]
    ct = [sum(t[i][j] for i in range(n)) for j in range(m)]
    edges = list(product(range(n), range(m)))
    W = sum(r)
    c_2 = -Q(1,2)*sum(t[i][j] for i,j in edges)
    tri = sum(x**3 for x in r+c)-sum(w[i][j]**3 for i,j in edges)
    c_3 = Q(1,2)*sum(w[i][j]*s[i][j]**2 for i,j in edges)-Q(1,6)*tri
    A = sum(w[i][j]*s[i][j]**3 for i,j in edges)
    B = sum(x*x for x in rt+ct)-sum(t[i][j]**2 for i,j in edges)
    C = sum(x*x*y for x,y in zip(r+c,rt+ct))-sum(w[i][j]**3*s[i][j] for i,j in edges)
    D = sum(x*x*(x*x-y) for x,y in zip(r+c,r2+c2))+sum(t[i][j]**2 for i,j in edges)
    E = sum(w[i][j]**2*(r[i]-w[i][j])*(c[j]-w[i][j]) for i,j in edges)
    K = sum(x**4 for x in r+c)-sum(w[i][j]**4 for i,j in edges)
    return [Q(0),W,c_2,c_3,Q(-4*A-12*B+12*C-3*D+6*E+K,24)]


def rectangles(w):
    # Gram contraction, cubic reference implementation.
    n,m=len(w),len(w[0])
    gram=[[sum(w[i][j]*w[x][j] for j in range(m)) for x in range(n)] for i in range(n)]
    trace=sum(x*x for row in gram for x in row)
    return Q(trace-sum(sum(x*x for x in row)**2 for row in w)-sum(sum(w[i][j]**2 for i in range(n))**2 for j in range(m))+sum(x**4 for row in w for x in row),4)


def rooted_rectangles(w, i):
    return Q(sum(sum(a*b for a,b in zip(w[i],row))**2-sum((a*b)**2 for a,b in zip(w[i],row)) for x,row in enumerate(w) if x!=i),2)


def coeffs(w):
    a=local_terms(w); a[4]+=rectangles(w); return a


def delete(w, side, v):
    return [[Q(0) if (i if side==0 else j)==v else x for j,x in enumerate(row)] for i,row in enumerate(w)]


def local_coeffs(w, side, v):
    a=local_terms(w); b=local_terms(delete(w,side,v)); out=[y-x for x,y in zip(a,b)]
    out[4]-=rooted_rectangles(w if side==0 else list(map(list,zip(*w))),v)
    return out


def matching_poly(w):
    n,m=len(w),len(w[0])
    @lru_cache(None)
    def rec(i, used):
        if i==n: return (Q(1),)
        z=list(rec(i+1,used))+[Q(0)]
        for j in range(m):
            if used>>j&1 or w[i][j]==0: continue
            for k,x in enumerate(rec(i+1,used|(1<<j))): z[k+1]+=w[i][j]*x
        return tuple(z)
    return rec(0,0)


def series_log(z,k=4):
    z=list(z)+[Q(0)]*(k+1)
    c=[Q(0)]
    for j in range(1,k+1):
        c.append(z[j]-sum(Q(i,j)*c[i]*z[j-i] for i in range(1,j)))
    return c


def exp_taylor(x, eps):
    p=1
    while Q(3,2**p)>eps/4:p+=1
    a=t=Q(1)
    for j in range(1,p+1):t=t*x/j; a+=t
    return a


def approx(w, eps, side=None, v=None):
    n=len(w); assert n==len(w[0]); assert all(0<=x<=Q(1,16*n*n) for row in w for x in row)
    maxk=4
    for k in range(1,maxk+1):
        b=Q(1,(4*n)**k) if side is None else Q(2,(4*n)**(k+1))
        if b<=eps/4:break
    else: raise ValueError('precision outside four-term scheme')
    if side is None:
        c=local_terms(w)
        if k==4:c[4]+=rectangles(w)
    else:c=local_coeffs(w,side,v)
    return exp_taylor(sum(c[:k+1]),eps)


def main():
    rng=Random(20261202); tests=local=precision=0
    # Exhaust every 0/1 pattern on 2x3, then random signed and rational weights.
    cases=[[[Q(bits[3*i+j]) for j in range(3)] for i in range(2)] for bits in product((0,1),repeat=6)]
    for n,m in [(1,1),(2,2),(3,4),(4,4),(5,3),(5,5)]:
        for _ in range(30):cases.append([[Q(rng.randrange(-4,5),rng.randrange(1,6)) for j in range(m)] for i in range(n)])
    for w in cases:
        a=coeffs(w); b=series_log(matching_poly(w)); assert a==b,(w,a,b); tests+=1
        for side, size in enumerate((len(w),len(w[0]))):
            for v in range(size):
                b=series_log(matching_poly(delete(w,side,v)))
                assert local_coeffs(w,side,v)==[y-x for x,y in zip(a,b)]; local+=1
    for n in range(2,8):
        for trial in range(8):
            w=[[Q(rng.randrange(11),160*n*n) for j in range(n)] for i in range(n)]
            z=sum(matching_poly(w))
            for k in range(1,5):
                eps=Q(4,(4*n)**k)
                f=approx(w,eps);assert abs(f/z-1)<=eps;precision+=1
                for side in (0,1):
                    v=rng.randrange(n);eps2=Q(8,(4*n)**(k+1)); h=sum(matching_poly(delete(w,side,v)))/z
                    f=approx(w,eps2,side,v);assert abs(f/h-1)<=eps2;precision+=1
    # Verify gradient block restriction by explicitly multiplying integer matrices.
    for m in range(1,6):
        for _ in range(10):
            A=[[rng.randrange(-3,4) for _ in range(m)] for _ in range(m)]
            B=[[rng.randrange(-3,4) for _ in range(m)] for _ in range(m)]
            W=[a+[0]*m for a in A]+[[int(i==j) for j in range(m)]+B[i] for i in range(m)]
            for i,j in product(range(m),repeat=2):
                assert sum(sum(W[i][k]*W[x][k] for k in range(2*m))*W[x][m+j] for x in range(2*m))==sum(A[i][k]*B[k][j] for k in range(m))
    print(json.dumps({'coefficient_cases':tests,'rooted_coefficient_cases':local,'relative_error_checks':precision,'gradient_block_cases':50,'status':'all exact rational checks passed'},indent=2))
if __name__=='__main__':main()
