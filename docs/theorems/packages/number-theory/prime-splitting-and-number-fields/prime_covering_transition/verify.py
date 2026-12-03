#!/usr/bin/env python3
"""Numerical checks, not a formal proof. Python 3 + scipy, numpy."""
import math
import csv
from pathlib import Path
import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln, logsumexp
from scipy.stats import poisson

HERE = Path(__file__).resolve().parent

def D(mu,k):
    return mu-k+k*math.log(k/mu)

def logtail(mu,k):
    if k < 0: return -math.inf
    j = np.arange(k+1, dtype=float)
    return float(logsumexp(-mu + j*math.log(mu) - gammaln(j+1)))

def F(mu,k):
    return D(mu,k)+0.5*math.log(2*math.pi*k)+math.log1p(-k/mu)

def leading(a):
    return brentq(lambda b:D(b,a)-1, a, a+2+10*math.sqrt(a+1))

def quantile(H,l):
    return brentq(lambda b:H+logtail(b,l), 0.001, (leading(max(l/H,1e-8))+2)*H)

def checks():
    for a in [0.01,0.1,1,10,100]:
        b=leading(a); z=a/b; h=1-z
        assert b*h*h <= 2+1e-12
        assert -h-math.log(z)>0
    # Exact joint Poisson tail versus the tilt bound (a finite diagnostic).
    max_scaled=0
    for mu in [20,80,320]:
        for v in [0.2,0.5,0.8]:
            k=int(mu*v); p=logtail(mu,k)
            for frac in [0.001,1/24,0.2,0.5]:
                d=mu*frac
                joint=logsumexp([poisson.logpmf(g,d)+2*logtail(mu-d,k-g) for g in range(k+1)])
                scaled=math.exp(joint-2*p-d*(1-k/mu)**2)
                max_scaled=max(max_scaled,scaled)
                assert math.isfinite(scaled)
    print(f'Maximum scaled bivariate ratio on finite grid: {max_scaled:.9f}')
    # Quantile centering, fixed common-shock conditional means.
    with (HERE/'finite_shock_checks.csv').open('w',newline='') as f:
        writer=csv.writer(f); writer.writerow(['H','a','c','x','g','B','explicit_center_error','conditional_mean','limiting_mean','relative_error'])
        for a in [0.25,1.,4.]:
            b=leading(a); z=a/b; h=1-z
            for H in [50,200,800,3200]:
                l=round(a*H)-1; B=quantile(H,l); ar=l/H; br=leading(ar); hr=1-ar/br
                explicit=br*H-(0.5*math.log(2*math.pi*l)+math.log(hr))/hr
                assert abs(H+logtail(B,l))<1e-7
                for c in [0.,0.5,2.]:
                    for x in [-1.,0.,1.]:
                        lam=B+x/h; u=c/H; gamma=b*c
                        for g in [0,1,3]:
                            value=math.exp(H+logtail((1-u)*lam,l-g)); target=math.exp(-x+h*gamma)*z**g
                            writer.writerow([H,a,c,x,g,B,explicit-B,value,target,value/target-1])
    # Strong-shock deterministic centering and the signed conditional log mean.
    with (HERE/'gaussian_shock_checks.csv').open('w',newline='') as f:
        writer=csv.writer(f); writer.writerow(['H','a','u','Gamma','x','g','standardized_g','scaled_log_mean','asymptotic_prediction','relative_center_shift'])
        a=1.; b=leading(a); z=a/b; h=1-z
        for H in [100,400,1600,6400,25600]:
            l=round(a*H)-1; B=quantile(H,l); u=0.1*H**(-0.25)
            A=brentq(lambda y:F((1-u)*y,l-u*y)-H, l+1, (b+1)*H)
            gamma=u*A
            assert abs(F((1-u)*A,l-u*A)-H)<1e-7
            for x in [-1.,0.,1.]:
                lam=A+abs(math.log(z))/h*math.sqrt(gamma)*x
                for v in [-1.,0.,1.]:
                    g=max(0,round(u*lam+v*math.sqrt(gamma)))
                    zr=(g-u*lam)/math.sqrt(gamma)
                    scaled=(H+logtail((1-u)*lam,l-g))/math.sqrt(gamma)
                    target=-abs(math.log(z))*(x+zr)
                    writer.writerow([H,a,u,gamma,x,g,zr,scaled,target,(A-B)/(u*B)])
    gamma=3.; x=0.4; z=0.3; h=1-z
    gs=np.arange(100); probabilities=poisson.pmf(gs,gamma); L=np.exp(-x+h*gamma)*z**gs
    assert abs(np.dot(probabilities,L)-math.exp(-x))<1e-12
    assert abs(np.dot(probabilities,L**2)-math.exp(-2*x+gamma*h*h))<1e-10
    assert np.dot(probabilities,np.exp(-L))>math.exp(-math.exp(-x))
    # Verify overlap exponent bound for all j in a finite grid; monotonicity proves the full bound.
    assert max((j+1)*24.**(-j) for j in range(1,100))==1/12
    print('Quantile roots, center roots, tilted ratios, mixed-Poisson moment identities and overlap constants checked.')
    print('CSV outputs are deterministic diagnostic tables; no Monte Carlo or formal verification claimed.')

if __name__=='__main__': checks()
