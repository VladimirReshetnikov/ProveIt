#!/usr/bin/env python3
"""Exact rational regression checks plus numerical illustrations.
Finite tests do not establish asymptotic statements or the imported theorem.
"""
from fractions import Fraction as Q
from math import exp, log, ceil, sqrt, comb, pi
from decimal import Decimal, localcontext
from random import Random
from estimate import price, price_grid, estimate
import csv

rng=Random(20261202)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def h(a): return 1/sum(1/x for x in a) if all(a) else Q(0)
def D(a): return sum(a)-h(a)
def b(w,t): return tuple(t*(1-x*x) for x in w)
def rounded_w(w,M):
    k=[1+int((M-3)*x) for x in w]
    for i in range(M-sum(k)): k[i]+=1
    return tuple(Q(x,M) for x in k)
def patch(t):
    M=ceil(sqrt(t)); J=M//16
    return [(Q(1,4)+Q(i,M), Q(1,4)+Q(j,M),Q(1,2)-Q(i+j,M)) for i in range(J+1) for j in range(J+1)]
def logs(w,t):
    x,y,z=b(w,Q(t))
    return ((x+z-y)/2,(x+y-z)/2,(y+z-x)/2)
def dimensions(w,t):
    with localcontext() as ctx:
        ctx.prec=ceil(t/log(10))+32
        return tuple(int((Decimal(x.numerator)/Decimal(x.denominator)).exp()) for x in logs(w,t))
def pairlog(d):
    A,B,C=map(log,d); return (A+B,B+C,C+A)
def singleton_log(d):
    x,y,z=sorted(map(log,d),reverse=True)
    return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z) if z else x+y

def simplex_random():
    xs=[rng.randint(1,10000) for _ in range(3)]
    return tuple(Q(x,sum(xs)) for x in xs)

checks=0
for _ in range(1600):
    w,v=simplex_random(),simplex_random()
    a=price(v); t=Q(rng.randint(1,10000),rng.randint(1,50))
    assert D(a)==1 and sum(a)<=Q(9,8)
    assert h(a)==sum(x*y*y for x,y in zip(a,v))
    assert t-dot(b(w,t),a)==t*sum(x*(y-z)**2 for x,y,z in zip(a,w,v))
    M=rng.randint(3,1000); w0=rounded_w(w,M)
    assert sum(w0)==1 and min(w0)>0
    assert max(abs(x-y) for x,y in zip(w,w0))<=Q(4,M)
    assert t-dot(b(w,t),price(w0))<=18*t/M**2
    checks+=6
for M in range(3,40):
    assert len(list(price_grid(M)))==3+comb(M-1,2)
    checks+=1
for w in [(Q(1),Q(0),Q(0)),(Q(1,2),Q(1,2),Q(0)),(Q(0),Q(0),Q(1))]:
    for M in range(3,31):
        v=rounded_w(w,M)
        assert min(v)>0 and sum(v)==1 and max(abs(x-y) for x,y in zip(w,v))<=Q(4,M)
        assert 1-dot(b(w,Q(1)),price(v))<=Q(18,M*M)
        checks+=2
print(f'Exact rational identity/grid checks: {checks} passed')

# Integer realization and independent singleton exponent formula.
for t in (16,64,256,400,1024):
    for w in patch(t):
        d=dimensions(w,t); bb=pairlog(d); orig=b(w,t)
        assert all(-1e-10<=float(x)-y<=4*exp(-t/4)+1e-10 for x,y in zip(orig,bb))
        assert t-4.5*exp(-t/4)-1e-9<=singleton_log(d)<=t+1e-9
print('Integer-shape realization checks: passed (floating-point comparisons)')

# Approximate scaled joint peak at all sampled centers, plus extra grid points.
# For illustrations we use continuous unrounded shapes and stable exp(-loss).
# This is a lower estimate of the joint peak, not a certified optimizer.
with open('packing_examples.csv','w',newline='') as f:
    writer=csv.writer(f); writer.writerow(['t','shapes','sampled_peak_over_exp_t','individual_sum_over_sampled_peak','analytic_peak_upper'])
    for t in (256,1024,4096,16384,65536,262144):
        ws=[tuple(map(float,w)) for w in patch(t)]
        sample=ws if len(ws)<=300 else ws[::max(1,len(ws)//300)]
        sample=sample+[tuple(map(float,simplex_random())) for _ in range(40)]
        def eval_at(v):
            a=price(v)
            return sum(exp(-t*sum(x*(y-z)**2 for x,y,z in zip(a,w,v))) for w in ws)
        peak=max(map(eval_at,sample)); C0=1728+(2+sqrt(96*pi))**2
        assert peak<=C0+1e-9
        writer.writerow([t,len(ws),f'{peak:.9f}',f'{len(ws)/peak:.9f}',f'{C0:.9f}'])
        print(f'Illustration t={t:6d} shapes={len(ws):5d} sampled normalized peak={peak:.6f}')

# Conditional certified approximation for a known singleton and exact all-ones sum.
for blocks,true_log in [([[2,2,2]],2.25*log(2)),([[1,1,1,7]],log(7)),([[4,2,4]],singleton_log((4,2,4)))]:
    res=estimate(blocks,Q(1)); lo,hi=map(float,(res['log_lower'],res['log_upper']))
    assert lo-1e-12<=true_log<=hi+1e-12 and hi-lo<=0.5
    print('Interval check:',blocks,res['log_lower'],res['log_upper'])
print('All regression checks passed.')
