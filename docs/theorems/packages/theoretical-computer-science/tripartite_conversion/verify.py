#!/usr/bin/env python3
"""Reproduce finite checks accompanying paper.tex. Grid tests are exploratory,
not certified minimization or a replacement for the analytical proofs."""
from fractions import Fraction as Q
from itertools import product
from math import log2, sqrt
import sympy as sp


def eta(a):
    return 1/sum(1/x for x in a) if all(a) else Q(0)


def D(a):
    return sum(a)-eta(a)


def c(x):
    return tuple(sum(x)-v for v in x)


def dot(x,y):
    return sum(u*v for u,v in zip(x,y))


def profile_grid(m):
    for i in range(m+1):
        for j in range(m-i+1):
            v=(Q(i,m),Q(j,m),Q(m-i-j,m))
            scale=1/D(v)-1
            for k in range(m+1):
                yield tuple((1+Q(k,m)*scale)*x for x in v)


def support(z):
    z=tuple(map(Q,z)); v=c(z)
    if all(t>0 for t in z) and all(t>0 for t in c(tuple(1/x for x in z))) and all(1/z[i]<sum(1/z[j] for j in range(3) if j!=i) for i in range(3)):
        sigma=z[0]*z[1]+z[1]*z[2]+z[2]*z[0]
        bound=sigma*sigma/(4*z[0]*z[1]*z[2])
        w=tuple(1-2*z[(i+1)%3]*z[(i+2)%3]/sigma for i in range(3))
        b=tuple(1/t for t in w)
        a=tuple(x/D(b) for x in b)
        assert sum(w)==1 and min(w)>0
        assert all(vv==bound*(1-ww*ww) for vv,ww in zip(v,w))
    else:
        i=max(range(3),key=v.__getitem__)
        a=tuple(Q(int(j==i)) for j in range(3)); bound=max(v)
    assert sum(a)>=1 and D(a)<=1 and dot(v,a)==bound
    return bound


grid=tuple(set(profile_grid(9)))
for a in grid:
    assert 1<=sum(a)<=Q(9,8) and D(a)<=1
    d=c(a); assert all(0<=x<=1 for x in d)
    k=tuple(min(d[j] for j in range(3) if i!=j) for i in range(3))
    assert sum(a[i]/k[i] for i in range(3) if a[i]>0)<=2
print(f'Arm region and factor-two inequalities: {len(grid)} distinct rational grid points.')
for z in product(range(-2,4),repeat=3):
    b=support(z)
    assert all(dot(c(z),a)<=b for a in grid)
print(f'Signed support formula: exact maximizing witnesses for 216 integer vectors; {216*len(grid)} rational inequalities checked.')

for s in (3,5,9,101,1001,10001):
    q=(s*s+1)//2; b=q+1-s
    ru=(q+1,q+1,2*q); rv=(b+s,b+s,1+s*s)
    assert ru==rv and b>=1
    upper=log2(2*sqrt(q))/log2(q+1)
    print(f'Identical cut ranks, s={s:5d}: {ru}; rate in [0.5, {upper:.10f}]')

r=sp.symbols('r'); p=9*r**4-76*r**3+168*r**2-104*r+4
assert sp.expand((3*r*r-6*r+2)**2-40*r*(r-1)*(r-2)-p)==0
assert p.subs(r,sp.Rational(536,100))<0<p.subs(r,sp.Rational(537,100))
f=sp.Poly(p,r,modulus=43)
# modular polynomial power using repeated squaring
power=sp.Poly(1,r,modulus=43); base=sp.Poly(r,r,modulus=43); e=43**2
while e:
    if e%2: power=(power*base).rem(f)
    base=(base*base).rem(f); e//=2
rem=(power-sp.Poly(r,r,modulus=43)).rem(f)
gcd=sp.gcd(f,rem)
assert gcd.degree()==0
print('Quartic irreducibility certificate modulo 43:')
print('  remainder of r^(43^2)-r:',rem.as_expr())
print('  gcd:',gcd.as_expr())
a,b=Q(536,100),Q(537,100)
def evalp(t): return ((9*t-76)*t+168)*t*t-104*t+4
for _ in range(70):
    m=(a+b)/2
    if evalp(m)<=0: a=m
    else: b=m
assert evalp(a)<0<evalp(b)
print(f'Quartic isolation: [{float(a):.15f}, {float(b):.15f}], exact interval width {b-a}')
print('Cut bound: 11/2. Exact isolating endpoints:',a,b)

# Direct grid minimization: only an upper estimate, not a rigorous certificate.
def L(resource,a):
    logs=[log2(g)+sum(log2(x)*d for x,d in zip(xs,c(a))) for g,xs in resource]
    maxv=max(logs)
    return maxv+log2(sum(2**(v-maxv) for v in logs))

def grid_min(U,V,grid):
    vals=[]
    for a in grid:
        lv=L(V,a)
        if lv>0: vals.append(L(U,a)/lv)
    return min(vals)

fg=[tuple(map(float,a)) for a in profile_grid(36)]
q=2
cases=[('quartic',[(q**10,(1,q,q*q))],[(1,(q,q,q))],float((a+b)/2)),
       ('pure-source gap',[(q*q,(1,1,1))],[(1,(q,q,q))],8/9),
       ('two tags to opposite wire',[(1,(16,1,1)),(1,(1,16,1))],[(1,(1,1,16))],.5+1/log2(16))]
for name,U,V,true in cases:
    value=grid_min(U,V,fg)
    assert true-1e-10<=value<=true+.002
    print(f'Exploratory grid {name}: {value:.12f} (analytic {true:.12f})')
print('All finite checks passed. Grid comparisons are not proofs of the continuum results.')
