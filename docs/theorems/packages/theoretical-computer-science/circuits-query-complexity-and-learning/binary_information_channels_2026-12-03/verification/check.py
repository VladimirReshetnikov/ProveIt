#!/usr/bin/env python3
"""Numerical regression tests for the manuscript; not proof certificates.
Requires Python 3 and NumPy. All random choices use a fixed seed.
"""
from pathlib import Path
from itertools import product
from math import log, comb
import json
import numpy as np

L = log(2)
TOL = 3e-10
rng = np.random.default_rng(20261203)

def psi(a):
    a = np.clip(np.asarray(a, dtype=float), -1, 1)
    p, q = (1+a)/2, (1-a)/2
    with np.errstate(divide='ignore', invalid='ignore'):
        return L + np.where(p>0,p*np.log(p),0) + np.where(q>0,q*np.log(q),0)

def inv(s):
    lo, hi = np.zeros_like(s), np.ones_like(s)
    s=np.clip(s,0,L)
    for _ in range(52):
        m=(lo+hi)/2
        lower=psi(m)<s
        lo=np.where(lower,m,lo); hi=np.where(lower,hi,m)
    return np.where(s==L,1,np.where(s==0,0,(lo+hi)/2))

def cube(n):
    return np.array(list(product([-1,1],repeat=n)),dtype=float)

def info(u, X, r):
    # u has shape (number of summaries, number of inputs).
    W = np.prod((1+X[:,None,:]*X[None,:,:]*np.asarray(r))/2,axis=-1)
    return psi(u@W).mean(axis=1)-psi(u.mean(axis=1))

def summaries(n):
    m=2**n
    if n<=3:
        boolean=np.array(list(product([-1,1],repeat=m)),dtype=float)
    else:
        boolean=rng.choice([-1.,1.],size=(2048,m))
    soft=rng.uniform(-1,1,size=(512,m))
    x=cube(n)
    coord=np.vstack([x[:,i]*a+b for i in range(n) for b,a in [(0,1),(0,.5),(.3,.4),(-.2,.8),(.5,.5)]])
    return np.vstack((boolean,soft,coord))

class Check:
    def __init__(self):self.stats={}
    def lower(self,name,values):
        v=np.asarray(values,dtype=float)
        assert np.all(np.isfinite(v)),name
        s=self.stats.setdefault(name,{'count':0,'min_slack':float('inf')})
        s['count']+=v.size;s['min_slack']=min(s['min_slack'],float(v.min()))
        if v.min() < -TOL: raise AssertionError((name,v.min()))
    def equal(self,name,values):
        v=np.abs(np.asarray(values,dtype=float))
        s=self.stats.setdefault(name,{'count':0,'max_abs_error':0.})
        s['count']+=v.size;s['max_abs_error']=max(s['max_abs_error'],float(v.max()))
        if v.max()>TOL:raise AssertionError((name,v.max()))

c=Check()
for n in range(1,5):
    X=cube(n);u=summaries(n)
    J=info(u,X,np.ones(n)); A=inv(J)
    for _ in range(16):
        r,s=rng.uniform(0,1,(2,n))
        gap=info(u,X,np.maximum(r,s))+info(u,X,np.minimum(r,s))-info(u,X,r)-info(u,X,s)
        c.lower('lattice_supermodularity',gap)
    for low,high,p in [(0,1,.37),(.17,.84,.61),(0,.72,.4),(.33,1,.2)]:
        F={}
        for k in product([0,1],repeat=n):
            F[k]=info(u,X,np.where(k,high,low))
        lo,hi=F[(0,)*n],F[(1,)*n]
        iid=sum(p**sum(k)*(1-p)**(n-sum(k))*f for k,f in F.items())
        common=(1-p)*lo+p*hi
        bound=(1-p)*psi(low*A)+p*psi(high*A)
        c.lower('independent_vs_common',common-iid)
        c.lower('universal_curve',bound-iid)
        c.lower('homogeneous_imported_bound',bound-common)
        if n>=2:
            tc=hi-lo-sum(F[tuple(int(j==i) for j in range(n))]-lo for i in range(n))
            coeff=((1-p)-(1-p)**n)/(n-1)
            c.lower('total_correlation_nonnegative',tc)
            c.lower('quantitative_two_level',common-iid-coeff*tc)
        for i in range(n):
            q=np.array([.1,.5,1.])[:,None]*X[:,i][None,:]
            result=sum(p**sum(k)*(1-p)**(n-sum(k))*info(q,X,np.where(k,high,low)) for k in F)
            c.equal('soft_coordinate_attainment',result-((1-p)*psi(low*np.array([.1,.5,1.]))+p*psi(high*np.array([.1,.5,1.]))))
    # Nonidentical stochastically ordered two-point reliabilities.
    low,high=.1,.9
    probs=np.linspace(.1,.8,n)
    expectation=0
    for k in product([0,1],repeat=n):
        prob=np.prod(np.where(k,probs,1-probs))
        expectation+=prob*info(u,X,np.where(k,high,low))
    c.lower('ordered_channel_curve',(1-probs[-1])*psi(low*A)+probs[-1]*psi(high*A)-expectation)
    # Three-level iid law and arbitrary dependence with identical marginals.
    levels=np.array([.05,.42,.93]);weights=np.array([.2,.3,.5])
    iid=sum(np.prod(weights[list(k)])*info(u,X,levels[list(k)]) for k in product(range(3),repeat=n))
    common=sum(w*info(u,X,np.full(n,r)) for w,r in zip(weights,levels))
    c.lower('three_level_comonotone',common-iid)
    # Each cyclic shift of a uniform state has the same uniform marginals.
    cyclic=sum(info(u,X,levels[(j+np.arange(n))%3]) for j in range(3))/3
    uniform_common=sum(info(u,X,np.full(n,r)) for r in levels)/3
    c.lower('dependent_equal_marginals',uniform_common-cyclic)

# Check the one-variable strictness gap at interior parameters.
b=rng.uniform(.03,.93,2000); a=(1-b)*rng.uniform(.15,1,2000); r=rng.uniform(.05,.95,2000)
j=(psi(b+a)+psi(b-a))/2-psi(b)
a0=inv(j)
gap=psi(r*a0)-((psi(b+r*a)+psi(b-r*a))/2-psi(b))
assert np.min(gap)>0, gap.min()
c.lower('biased_coordinate_strictness',gap)
# Fixed capacity extremal curves.
for _ in range(1000):
    rr=rng.uniform(0,1,8); w=rng.dirichlet(np.ones(8)); a=rng.uniform(0,1)
    C=w@psi(rr); J=psi(a); phi=w@psi(rr*a)
    c.lower('capacity_lower',phi-C*J/L)
    c.lower('capacity_upper',psi(inv(np.asarray(C))*a)-phi)
# Exact equality of sharp coefficient in the relative-parity example, numerically evaluated.
for n in range(2,16):
    for p in (.05,.2,.5,.8,.95):
        g=sum(comb(n,k)*p**k*(1-p)**(n-k)*max(k-1,0)*L for k in range(n+1))
        c.equal('sharp_coefficient_example',p*(n-1)*L-g-((1-p)-(1-p)**n)*L)
# Profile power series with explicit tail bound for a<1.
for _ in range(100):
    rr=rng.uniform(0,1,5);w=rng.dirichlet(np.ones(5));a=rng.uniform(0,.95)
    exact=w@psi(a*rr)
    approx=sum((w@(rr**(2*k)))*a**(2*k)/(2*k*(2*k-1)) for k in range(1,101))
    c.equal('profile_moment_expansion',exact-approx)
report={'seed':20261203,'numpy':np.__version__,'tolerance':TOL,'status':'PASS','checks':c.stats,'total_checks':sum(s['count'] for s in c.stats.values()),'note':'Floating-point regression checks only. No proof-assistant certificate.'}
output=Path(__file__).with_name('results.json');output.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
