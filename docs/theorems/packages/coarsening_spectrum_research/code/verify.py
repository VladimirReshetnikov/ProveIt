#!/usr/bin/env python3
"""Exact finite checks of the determinantal/coarsening construction.
No dependencies outside the Python standard library. Not a proof of EP.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations
from math import factorial, prod, log
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]

def parity(p):
    return sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p))) % 2

def graph(p):
    return tuple(sorted(tuple(sorted((i,j))) for i,j in enumerate(p) if i!=j))

def merge(g, i, j):
    def rep(v): return i if v == j else v
    return tuple(sorted(tuple(sorted((rep(a),rep(b)))) for a,b in g if rep(a)!=rep(b)))

def shape(g, r, q):
    deg = Counter(v for e in g for v in e)
    return tuple(q**deg[i] for i in range(r))

def sum_shape(gs, r, q):
    return tuple(sum(shape(g,r,q)[i] for g in gs) for i in range(r))

def mult(g,h): return tuple(sorted(g+h))

def times(gs,hs): return [mult(g,h) for g in gs for h in hs]

def bareiss(a):
    a = [list(row) for row in a]
    n, prev, sign = len(a), 1, 1
    for k in range(n-1):
        if a[k][k] == 0:
            i = next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None: return 0
            a[k],a[i] = a[i],a[k]; sign *= -1
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=a[i][j]*pivot-a[i][k]*a[k][j]
                assert num % prev == 0
                a[i][j]=num//prev
        for i in range(k+1,n): a[i][k]=0
        prev=pivot
    return sign*a[-1][-1]

def value(gs,mat): return sum(prod(mat[i][j] for i,j in g) for g in gs)

def split(r):
    result=[[],[]]
    for p in permutations(range(r)): result[parity(p)].append(graph(p))
    return result

def main():
    records=[]
    for r in range(3,8):
        A,B=split(r)
        assert len(A)==len(B)==factorial(r)//2
        assert sum_shape(A,r,2)==sum_shape(B,r,2)==(factorial(r-1)//2*(1+4*(r-1)),)*r
        for i,j in combinations(range(r),2):
            assert Counter(merge(g,i,j) for g in A)==Counter(merge(g,i,j) for g in B)
        for u,v in [(2,2),(2,3),(3,5)]:
            m=[[1 if i==j else v if i==0 or j==0 else u for j in range(r)] for i in range(r)]
            expected=(1-u)**(r-2)*(1+(r-2)*u-(r-1)*v*v)
            assert value(A,m)-value(B,m)==bareiss(m)==expected
        records.append({'r':r,'permutations':factorial(r),'pair_merges':r*(r-1)//2,'local_dimension_binary':sum_shape(A,r,2)[0], 'determinants_checked':3})
    A,B=split(3)
    X=times(A,[((0,1),)])+times(B,[((1,2),)])
    Y=times(B,[((0,1),)])+times(A,[((1,2),)])
    assert sum_shape(X,3,2)==sum_shape(Y,3,2)==(27,36,27)
    for i,j in combinations(range(3),2):
        assert Counter(merge(g,i,j) for g in X)==Counter(merge(g,i,j) for g in Y)
    # Directly test the integer quadratic construction in three parties.
    L=times(A,A)+times(B,B); N=times(A,B)*2
    # P(t)=(4t-5)(7-5t) = -35+53t-20t^2.
    P=[-35,53,-20]
    powers=[[()], [((1,2),)], [((1,2),(1,2))]]
    U=[]; V=[]
    for c,pow_e in zip(P,powers):
        U += times(L if c>0 else N,pow_e)*abs(c)
        V += times(N if c>0 else L,pow_e)*abs(c)
    assert max(max(shape(g,3,2)) for g in U+V)<=64
    assert sum_shape(U,3,2)==sum_shape(V,3,2)
    for i,j in combinations(range(3),2):
        assert Counter(merge(g,i,j) for g in U)==Counter(merge(g,i,j) for g in V)
    for t in (1,2,3,4):
        mat=[[1,3,3],[3,1,t],[3,t,1]]
        assert value(U,mat)-value(V,mat)==(value(A,mat)-value(B,mat))**2*sum(c*t**j for j,c in enumerate(P))
    # At triangle lengths 2,2,1, t=2^(2/5) lies between 5/4 and 7/5.
    assert Fraction(5,4)**5 < 4 < Fraction(7,5)**5
    # Equilateral evaluation t=2^(2/3) lies above the selected interval.
    assert Fraction(7,5)**3 < 4
    rate=[]
    for n in [1,2,4,8,16,32]:
        q=2**(5*n); a=2**(4*n); b=2**(2*n)
        mat=[[1,a,a],[a,1,b],[a,b,1]]
        av,bv,xv,yv=(value(G,mat) for G in [A,B,X,Y])
        assert (av,bv)==(1+2*q*q,2*a*a+b*b)
        assert xv==av*a+bv*b and yv==bv*a+av*b and xv>yv
        swapped=[[mat[i][j] for j in [2,1,0]] for i in [2,1,0]]
        assert (value(X,swapped),value(Y,swapped))==(yv,xv)
        rate.append({'q':str(q),'spectral_X':str(xv),'spectral_Y':str(yv),'two_way_rate_upper_approx':log(yv)/log(xv)})
    assert rate[0]['spectral_X']=='34896' and rate[0]['spectral_Y']=='16644'
    example={'parties':3,'q':2,'format':[27,36,27], 'index_base':1,
             'interpretation':'Each listed graph is a separate direct-sum block. Every listed edge is an independent identity wire of dimension q. Repeated graphs are separate blocks.',
             'X':[[[i+1,j+1] for i,j in g] for g in X], 'Y':[[[i+1,j+1] for i,j in g] for g in Y]}
    result={'status':'PASS','scope':'Finite symbolic graph checks, exact integer/rational certificates; not a formal proof of the general theorem or EP.',
            'coarsening_and_determinant_checks':records,
            'quadratic_example':{'coefficients_in_ascending_order':P,'summands_U':len(U),'summands_V':len(V),'format':sum_shape(U,3,2),'max_constituent_dimension':max(max(shape(g,3,2)) for g in U+V)},
            'rate_certificates':rate}
    out=ROOT/'verification'; out.mkdir(exist_ok=True)
    (out/'explicit_example_r3.json').write_text(json.dumps(example,indent=2)+'\n')
    (out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
