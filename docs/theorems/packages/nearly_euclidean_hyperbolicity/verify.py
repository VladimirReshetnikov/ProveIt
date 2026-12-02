#!/usr/bin/env python3
"""Exact algebra checks and rational regression tests of the transfer construction.

The illustrative seed is a product of four linear forms in three variables.
It is liftable; these tests check the algebra, not the nonliftable seed theorem.
The general mathematical claims are proved in paper.tex.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
import json
import sympy as S

rng = Random(20261201)
counts = {}

def tick(key, n=1):
    counts[key] = counts.get(key, 0) + n

def norm2(x):
    return sum(a*a for a in x)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def mul(t,x):
    return tuple(t*a for a in x)

# Exact symbolic identities, in independent formal variables.
r,t,s,l,v,delta = S.symbols('r t s ell v delta')
q = (2*r-t)*(r-s-delta*l)-(r-s)**2-v
expected = r*r-(t+2*delta*l)*r+t*(s+delta*l)-s*s-v
assert S.expand(q-expected)==0
tick('symbolic_quadratic_expansion')
assert S.expand(S.discriminant(q,r)-((t-2*s)**2+4*delta**2*l*l+4*v))==0
tick('symbolic_discriminant')
assert S.expand((t-2*s+2*s*s/t+2*v/t)-(t/2+2*(s-t/2)**2/t+2*v/t))==0
tick('symbolic_positive_root_sum_bound')

# An illustrative polyhedral seed p(s,u) = product(s + a_i*u_1 + b_i*u_2).
coeff = ((1,0),(-1,1),(0,-1),(1,1))
d=len(coeff)
M=F(2) # each coefficient vector has Euclidean norm at most sqrt(2) < 2
u1,u2,y0,y1,y2,eta=S.symbols('u1 u2 y0 y1 y2 eta')
seed=lambda a,b,c:S.prod(a+A*b+B*c for A,B in coeff)
Q=lambda t,s,u1,u2,delta:seed(t*s-s*s-u1*u1-u2*u2,t*delta*u1,t*delta*u2)
c=S.Rational(1,2)-eta
P=4**(2*d)*Q(t,t*c+y0/2,y1/2,y2/2,delta)*Q(t,t*c-y0/2,-y1/2,-y2/2,delta)
assert S.expand(P.subs({delta:0,eta:0})-(t*t-y0*y0-y1*y1-y2*y2)**(2*d))==0
tick('symbolic_lorentz_power_limit')
assert S.expand(P-P.subs({y0:-y0,y1:-y1,y2:-y2}, simultaneous=True))==0
tick('symbolic_central_symmetry')
assert S.expand(P.subs({t:1,y0:0,y1:0,y2:0})-(1-4*eta**2)**(2*d))==0
tick('symbolic_direction_value')

def lambdas(u):
    return tuple(A*u[0]+B*u[1] for A,B in coeff)

def lam(u):
    return min(lambdas(u))

def check_pair(t,x,de):
    s,u1,u2=x
    nn=norm2(x)
    pair_good=True
    for ell in lambdas((u1,u2)):
        disc=(t-2*s)**2+4*de*de*ell*ell+4*(u1*u1+u2*u2)
        total=t+2*de*ell
        prod=t*(s+de*ell)-nn
        assert disc==total**2-4*prod and disc>=0
        # Real quadratic roots both nonnegative iff sum and product nonnegative.
        pair_good &= total>=0 and prod>=0
        tick('exact_quadratic_pairs')
    claimed=(t>0 and t*(s+de*lam((u1,u2)))>=nn) or (t==0 and nn==0)
    assert pair_good==claimed
    tick('exact_cone_membership')

def W(x,de):
    return norm2(x)<=x[0]+de*lam(x[1:])

def H(y,de,et):
    v,*w=y
    return max(-4*et*v-2*de*lam(w),4*et*v-2*de*lam(mul(-1,w)))

def body(y,de,et):
    return norm2(y)+H(y,de,et)<=1-4*et*et

def rnd(lo=-30,hi=30,den=16):
    return F(rng.randint(lo,hi),den)

for eps in (F(1,2),F(1,8),F(1,64),F(99,100)):
    de,et=eps/(8*M),eps/8
    center=(F(1,2)-et,F(0),F(0))
    a=mul(-2,center)
    assert body(a,de,et) and W((F(0),)*3,de)
    assert norm2(mul(2,center)) < (2*center[0])
    # T=0, negative T and lattice sampling, all exact.
    for t0,s0,u0,v0 in product(range(-2,3),repeat=4):
        check_pair(F(t0), (F(s0,3),F(u0,3),F(v0,3)),de)
    for _ in range(2000):
        check_pair(rnd(),tuple(rnd() for _ in range(3)),de)
    # Exact comparison of direct intersection and the derived inequality.
    ins=[]
    for _ in range(4000):
        y=tuple(rnd(-24,24,24) for _ in range(3))
        b=body(y,de,et)
        assert b == (W(add(center,mul(F(1,2),y)),de) and W(add(center,mul(F(-1,2),y)),de))
        assert b == body(mul(-1,y),de,et)
        assert H(y,de,et)>=0
        if norm2(y)<=(1-eps)**2:
            assert b
            tick('inner_ball_membership')
        if b:
            assert norm2(y)<=1
            ins.append(y)
            tick('outer_ball_membership')
        tick('intersection_formula_and_symmetry')
    # Sample midpoint/modulus inclusions using rational displacements.
    # Unit directions on coordinate axes or rational points of the sphere.
    dirs=[(F(1),F(0),F(0)),(F(0),F(1),F(0)),(F(0),F(0),F(1)),(F(2,3),F(2,3),F(1,3)),(F(-3,5),F(4,5),F(0))]
    assert all(norm2(u)==1 for u in dirs)
    for _ in range(500):
        x,y=rng.choice(ins),rng.choice(ins)
        theta=F(rng.randrange(1,12),12)
        w=add(mul(1-theta,x),mul(theta,y))
        rad=theta*(1-theta)*norm2(add(x,mul(-1,y)))/4
        for direction in dirs:
            assert body(add(w,mul(rad,direction)),de,et)
            assert body(add(w,mul(-rad,direction)),de,et)
            tick('uniform_convexity_displacements',2)
    # Tangent transfer at original x=0: the reflected inequality is inactive.
    for _ in range(500):
        x=tuple(rnd(-20,20,10) for _ in range(3))
        margin=x[0]+de*lam(x[1:])
        if margin>0:
            step=min(F(1,2),margin/(2*norm2(x)))
            for _ in range(100):
                if W(add(mul(2,center),mul(-step,x)),de): break
                step/=2
            else: raise AssertionError('reflected inequality did not become inactive')
            assert W(mul(step,x),de)
            assert body(add(a,mul(2*step,x)),de,et)
            tick('positive_tangent_direction')
        elif margin<0:
            assert not W(mul(F(1,1024),x),de)
            tick('negative_tangent_direction')

print(json.dumps({'status':'PASS','seed':'illustrative product of four linear forms (liftable)',
    'arithmetic':'symbolic SymPy identities and exact fractions; no floating point tests',
    'checks':counts,'total':sum(counts.values()),
    'limits':'Tests do not prove the general statements or verify the adopted nonliftability theorem.'},indent=2))
