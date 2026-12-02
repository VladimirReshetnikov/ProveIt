#!/usr/bin/env python3
"""Exact finite checks of the analytic synthesis. Not a proof checker for SF.
Uses Python standard library only. All tests use rational arithmetic.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
from itertools import product
import json

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))

def add(a, b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[0], -a[1])
def sub(a,b): return add(a,neg(b))
def scale(a,s): return (a[0]*s,a[1]*s)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def abs2(a): return a[0]*a[0]+a[1]*a[1]
def inv(a): return scale(conj(a),1/abs2(a))
def power(a,n):
    x=ONE
    while n:
        if n%2: x=mul(x,a)
        a=mul(a,a)
        n//=2
    return x

def point(t):
    t=Q(t)
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))

@dataclass(frozen=True)
class Stage:
    j: int
    s: int
    z: tuple
    @property
    def delta(self): return Q(1,2**(2*self.s))
    @property
    def r(self): return 1-self.delta
    @property
    def w(self): return Q(1,2**((2*self.j+1)*self.s))
    def coefficient(self,n):
        v=power(self.z,n)
        return self.w*self.r**n*(2+2*v[0])
    def normalized_derivative(self,k,z):
        result=ZERO
        for a,m in ((ONE,2),(conj(self.z),1),(self.z,1)):
            numerator=power(scale(a,self.r),k)
            denominator=power(sub(ONE,mul(scale(a,self.r),z)),k+1)
            result=add(result,scale(mul(numerator,inv(denominator)),self.w*m))
        return result
    def bound(self,k): return 4*self.w/self.delta**(k+1)

def sum_derivative(stages,k,z):
    out=ZERO
    for U in stages: out=add(out,U.normalized_derivative(k,z))
    return out

def make_stage(prior,z):
    assert abs2(z)==1
    j=len(prior)+1
    prev=sum_derivative(prior,j,z)
    s=j
    while True:
        U=Stage(j,s,z)
        if 4*Q(1,2**s)<=Q(1,2**j):
            v=add(prev,U.normalized_derivative(j,z))
            if abs2(v)>(2**(j*j)+1)**2:
                return U
        s+=1

def finite_test(targets):
    stages=[]
    rows=[]
    for target in targets:
        U=make_stage(stages,target)
        stages.append(U)
        j=U.j
        assert U.s>=j
        assert all(U.bound(k)<=Q(1,2**j) for k in range(j))
        assert abs2(sum_derivative(stages,j,target))>(2**(j*j)+1)**2
        rows.append({'stage':j,'s':U.s,'target':[str(v) for v in target]})
    for U in stages:
        # Verify persistence in the full finite partial sum as well.
        assert abs2(sum_derivative(stages,U.j,U.z))>2**(2*U.j*U.j)
        assert abs2(sum_derivative(stages,U.j,conj(U.z)))>2**(2*U.j*U.j)
        assert all(U.coefficient(n)>=0 for n in range(24))
        assert sum(U.coefficient(n) for n in range(24))<=Q(1,2**U.j)
    rounding=[]
    for n in range(2,len(stages)+1):
        b=sum(U.coefficient(n) for U in stages[:n])
        d=(b*2**n).__floor__()
        remaining=sum(U.coefficient(n) for U in stages[n:])
        assert 0<=b-Q(d,2**n)<Q(1,2**n)
        assert 0<=remaining<=Q(1,2**n)
        assert 0<=b+remaining-Q(d,2**n)<Q(2,2**n)
        rounding.append({'n':n,'d_n':str(d)})
    return {'stages':rows,'rounded_prefix':rounding,'status':'PASS'}

def toy_prefix_test():
    # A toy K represented in dyadic parameter t by {0,1/4,3/4,1}.
    # True nodes have witnesses for every u, but can require delays.
    # False nodes fail at u=depth+1. Verify ancestor cutoff mechanism.
    K=(Q(0),Q(1,4),Q(3,4),Q(1))
    def true(node):
        d=len(node); k=int(node,2) if d else 0
        return any(Q(k,2**d)<=x<=Q(k+1,2**d) for x in K)
    def R(node,u,v):
        return (true(node) or u!=len(node)+1) and v>=u+len(node)
    def eligible(node,s):
        d=len(node)
        return all(any(R(node[:i],u,v) for v in range(s+1))
                   for i in range(d+1) for u in range(d))
    nodes=[''.join(p) for d in range(7) for p in product('01',repeat=d)]
    emitted=set()
    for s in range(15):
        for node in nodes:
            if len(node)<=s and eligible(node,s): emitted.add(node)
    assert all(node in emitted for node in nodes if true(node))
    for node in emitted:
        for i in range(len(node)+1):
            if not true(node[:i]): assert len(node)<=i+1
    return {'status':'PASS','tested_nodes':len(nodes),'emitted':len(emitted),
            'true_nodes':sum(map(true,nodes))}

if __name__=='__main__':
    minus=neg(ONE)
    i=(Q(0),Q(1))
    examples={'singleton':[ONE]*8,
              'opposite':[ONE,minus]*4,
              'asymmetric_targets':[ONE,i,ONE,point(Q(1,2)),ONE,conj(i),ONE,point(Q(1,3))]}
    print(json.dumps({'stage_tests':{k:finite_test(v) for k,v in examples.items()},
                      'dyadic_prefix_test':toy_prefix_test(),
                      'scope':'Finite exact arithmetic checks only. The infinite proofs are in paper.tex; no numerical Diophantine polynomial is provided.'},indent=2))
