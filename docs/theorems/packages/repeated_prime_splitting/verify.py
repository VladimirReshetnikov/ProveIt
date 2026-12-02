#!/usr/bin/env python3
"""Reproduce finite reduced-model calculations, not verify the imported theorems.

Use log(r) as input; r itself can be much larger than machine floating point.
Requires numpy, scipy, matplotlib. Run from this directory.
"""
import csv
import math
from pathlib import Path
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln, logsumexp, gammainc, ndtr
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
CSTAR = 1/(2-math.log(3))
KAPPA = 1-math.log(3)/2


def rate(u, v):
    return u if v == 0 else u-v-v*math.log(u/v)


def a(c):
    if c == 0:
        return 1.0
    hi = max(c+2, 2*c+2)
    while rate(hi,c) < 1:
        hi *= 2
    return brentq(lambda x: rate(x,c)-1, c, hi)


def log_survival(k, u):
    if u <= 0:
        return 0.0
    j = np.arange(k, dtype=float)
    return min(0.0, float(logsumexp(j*math.log(u)-gammaln(j+1))-u))


def quantile(logr, k):
    hi = 2*(logr+k+1)
    while log_survival(k,hi)>-logr:
        hi *= 2
    lam = brentq(lambda u: log_survival(k,u)+logr, 1e-12, hi)
    hazard = math.exp(-lam+(k-1)*math.log(lam)-gammaln(k)+logr)
    assert abs(log_survival(k,lam)+logr)<1e-7
    assert 0 < hazard < 1+1e-9
    return lam/3, 1/(3*hazard)


def max_cdf(logr,k,t):
    if t <= 0: return 0.0
    ls = log_survival(k,3*t)
    if ls == 0: return 0.0
    # If S is tiny, log(1-S)=-S(1+O(S)). Avoid overflow of r.
    log_neglog = ls if ls < -36 else math.log(-math.log1p(-math.exp(ls)))
    exponent = logr + log_neglog
    return 0.0 if exponent>700 else math.exp(-math.exp(exponent))


def master(logr,k,t):
    return float(gammainc(k,t))*max_cdf(logr,k,t)


def main():
    assert abs(a(CSTAR)/3-CSTAR)<1e-12
    assert rate(3*CSTAR,CSTAR)==1 or abs(rate(3*CSTAR,CSTAR)-1)<1e-12
    # Numerical identity behind the union bound, checked over a finite grid.
    for v in (0, .1, 1, 5, 100):
        for u in (max(1,v), max(2,1.1*v), max(3,10*v)):
            for b in (1,1.5,2,3,9):
                assert rate(b*u,v)+1e-9 >= b*rate(u,v)
    assert all(3**(h-1)>=1.5*h for h in range(2,100))
    # Exact limiting comparison model CDFs; r is represented by exp(L).
    out = HERE/'numerical_checks.csv'
    fields = ['regime','log_r','k','m','s','d_finite','cdf_at_m','target_at_m','coarse_cdf_at_1','coarse_target_at_1']
    with out.open('w',newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields); w.writeheader()
        for L in (20.,100.,500.,2000.,10000.):
            for label,c,beta in [('subcritical',.5,None),('critical_beta_-2',CSTAR,-2),('critical_beta_0',CSTAR,0),('critical_beta_2',CSTAR,2),('supercritical',2.,None)]:
                k=max(1,round(c*L+(beta or 0)*math.sqrt(L)))
                m,s=quantile(L,k)
                d=(m-k)/math.sqrt(k)
                if beta is not None:
                    dlim=-KAPPA*beta/math.sqrt(CSTAR)
                    target=float(ndtr(dlim))*math.exp(-1)
                    coarse_target=float(ndtr(1)) if 1>dlim else 0.0
                elif c<CSTAR:
                    target=math.exp(-1); coarse_target=''
                else:
                    target=0.; coarse_target=float(ndtr(1))
                w.writerow(dict(regime=label,log_r=L,k=k,m=m,s=s,d_finite=d,cdf_at_m=master(L,k,m),target_at_m=target,coarse_cdf_at_1=master(L,k,k+math.sqrt(k)),coarse_target_at_1=coarse_target))
                assert abs(max_cdf(L,k,m)-math.exp(-1))<1e-7
    for k in (1,2,5,10):
        m,s=quantile(10000,k)
        expansion=10000+(k-1)*math.log(10000)-math.lgamma(k)
        assert abs(3*m-expansion)<0.2
        assert abs(s-1/3)<0.002
    cs=np.linspace(0,3,301)
    ds=np.array([a(float(c))/3 for c in cs])
    fig,ax=plt.subplots(figsize=(7.3,4.0))
    ax.plot(cs,cs,'--',color='#c27824',label='Completely split pattern: $c$')
    ax.plot(cs,ds,':',linewidth=2.5,color='#467c9e',label='One-double-transposition maximum: $a(c)/3$')
    ax.plot(cs,np.maximum(cs,ds),color='#173d50',linewidth=2.5,label='Completion scale',alpha=.84)
    ax.axvline(CSTAR,color='#777777',linewidth=1)
    ax.scatter([CSTAR],[CSTAR],color='#173d50',zorder=5)
    ax.annotate(r'$c_* = 1/(2-\log 3)$',(CSTAR,CSTAR),xytext=(1.35,.55),arrowprops=dict(arrowstyle='-',color='#777777'),fontsize=10)
    ax.set(xlabel=r'Repetition density $c=k/\log r$',ylabel=r'Leading time $J/(24^r\log r)$',xlim=(0,3),ylim=(0,3.15))
    ax.grid(alpha=.17); ax.legend(loc='upper left',fontsize=9); fig.tight_layout()
    fig.savefig(HERE/'phase_diagram.pdf'); plt.close(fig)
    print(f'Critical constant: {CSTAR:.12f}')
    print(f'Critical beta=0 fine CDF at x=0: {0.5*math.exp(-1):.12f}')
    print('PASS: rate scaling grid, level separation, quantile equations, fixed-k expansion, reduced-model CDF at quantile')
    print('Numerical checks are finite tests, not formal proof or arithmetic sampling.')

if __name__=='__main__': main()
