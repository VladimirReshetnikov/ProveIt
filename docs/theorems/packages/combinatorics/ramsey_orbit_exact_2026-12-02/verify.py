#!/usr/bin/env python3
"""Exact finite certificate for the odd-moment obstruction; Python 3.8+.
No dependencies. All polynomial coefficients are in ascending order.
"""
from fractions import Fraction as Q
from math import factorial

P = 101
L = [74,11,0,10,21,0,86,100,0,35,36,0,46,97,0,66,23,0,
     19,91,0,42,15,94,0,20,0,13,0]
PIVOT_ROWS = [0,3,6,9,12,15,18,21,25,1,10,4,13,16,19,7,22,23,2,14,20,5,11,17,24,8,26]
EXPECTED = [73,22,16,99,79,47,33,55,11]


def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def ev(f,x):
    v=Q(0)
    for c in reversed(f):
        v=v*x+c
    return v


def der(f):
    return [i*f[i] for i in range(1,len(f))]


def integ(f,j):
    return [Q(0)]*j+[Q(c)*Q(factorial(i),factorial(i+j)) for i,c in enumerate(f)]


def constraints(fs):
    ds=[der(f) for f in fs]
    r=[ev(f,x) for x in range(1,7) for f in fs]
    r += [ev(d,0) for d in ds]
    for x,v,w in [(2,1,0),(3,0,1),(5,1,-1),(1,1,1)]:
        a,b,c=[ev(d,x) for d in ds]
        r += [v*a+w*b,v*b+w*c]
    assert len(r)==29
    return r


def mod(q):
    q=Q(q)
    return q.numerator*pow(q.denominator,-1,P)%P


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%P


def determinant(a):
    a=[row[:] for row in a];d=1;n=len(a)
    for j in range(n):
        k=next((k for k in range(j,n) if a[k][j]),None)
        if k is None:return 0
        if j!=k:a[j],a[k]=a[k],a[j];d=-d
        v=a[j][j];d=d*v%P
        a[j]=[x*pow(v,-1,P)%P for x in a[j]]
        for k in range(j+1,n):
            v=a[k][j];a[k]=[(x-v*y)%P for x,y in zip(a[k],a[j])]
    return d%P


def main():
    B=[0,0,1]
    for q in range(1,7):B=mul(B,[-q*q,0,1])
    H=[mul(B,[Q(-92,3),0,Q(19,3),0,Q(1,3)]),
       mul(B,[36,0,-13,0,1]),
       mul(B,[Q(-81,4),0,Q(-9,2),0,Q(3,4)])]
    assert B[2]==518400
    assert [2*f[2] for f in H]==[-31795200,37324800,-20995200]
    # Check all (even and odd) homogeneous constraints at signed nodes.
    for q in range(-6,7):assert all(ev(f,q)==0 for f in H)
    assert all(v==0 for v in constraints(H))
    for q,v,w in [(2,1,0),(3,0,1),(5,1,-1),(1,1,1)]:
        for x in [q,-q]:
            a,b,c=[ev(der(f),x) for f in H]
            assert v*a+w*b==v*b+w*c==0
    columns=[]
    for i in range(3):
        for d in range(1,18,2):
            fs=[[0],[0],[0]];fs[i]=[0]*d+[1]
            columns.append([mod(q) for q in constraints(fs)])
    assert len(columns)==27
    assert all(dot(L,col)==0 for col in columns)
    matrix=list(map(list,zip(*columns)))
    d=determinant([matrix[i] for i in PIVOT_ROWS])
    assert d==29
    print('modulus:',P,'; 27-column minor:',d)
    print('left-null check: all 27 columns annihilated')
    out=[]
    for j in range(3,20,2):
        y=[mod(q) for q in constraints([integ(f,j) for f in H])]
        r=dot(L,y);out.append(r)
        assert r!=0
        print('j = %2d : obstruction = %3d'%(j,r))
    assert out==EXPECTED
    print('all exact checks passed')

if __name__=='__main__':main()
