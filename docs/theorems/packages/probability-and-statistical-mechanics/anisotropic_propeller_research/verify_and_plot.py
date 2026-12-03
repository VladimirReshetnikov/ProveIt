#!/usr/bin/env python3
"""Symbolic identities and reproducible numerical sanity checks.

Run `python verify_and_plot.py` from the package directory. The symbolic
checks do not establish the optimization inequalities or the compactness
argument; those are proved in the paper. Quadrature is not certified.
"""
from math import acos, asin, cos, sin, sqrt, pi, factorial, gamma
from pathlib import Path
import numpy as np
import sympy as sy
from scipy.integrate import quad
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent


def symbolic_checks():
    a, b, r, c, u, kappa, t, g = sy.symbols('a b r c u kappa t g', real=True)
    Q = sy.Rational(9,2)*(a+b)+3*(a-b)*r+(a-3*b)*r*r/2
    rstar = 3*(a-b)/(3*b-a)
    assert sy.simplify(Q.subs(r,rstar)-18*b*b/(3*b-a)) == 0
    assert sy.simplify(Q.subs({b:2*a/3,r:1})-8*a) == 0
    C = (a*(1+c)**2+3*b*(1-c*c))/(4*sy.pi)
    cstar = a/(3*b-a)
    assert sy.simplify(C.subs(c,cstar)-9*b*b/(4*sy.pi*(3*b-a))) == 0
    assert sy.simplify(C.subs(c,1-u)-a/sy.pi-((6*b-4*a)*u-(3*b-a)*u*u)/(4*sy.pi)) == 0
    assert sy.simplify(C.subs(c,cstar)-a/sy.pi-(3*b-2*a)**2/(4*sy.pi*(3*b-a))) == 0
    B = (1-c*c)/(4*sy.pi**2)*(3*(a*a+b*b)*c*c+2*a*b*(1-c*c))
    assert sy.simplify(B.subs({b:a,c:sy.Rational(1,2)})-9*a*a/(16*sy.pi**2)) == 0
    K = 13*a*a/(6*sy.pi**2)
    assert sy.simplify(sy.diff(B.subs(c,1-u),u).subs({u:0,b:2*a/3})-K) == 0
    crit = sy.expand((t*(C-a/sy.pi)+t*t*B).subs({c:1-g*t,b:2*a/3-kappa*t}))
    assert sy.simplify(crit.coeff(t,3)-((K-3*kappa/(2*sy.pi))*g-a*g*g/(4*sy.pi))) == 0
    q = K*g-a*g*g/(4*sy.pi)
    assert sy.simplify(q.subs(g,2*sy.pi*K/a)-169*a**3/(36*sy.pi**3)) == 0
    print('PASS: quadratic maximum, exact sector value, gain, second-order and cubic identities.')


def formula(a,b):
    return a/pi if b<=2*a/3 else 9*b*b/(4*pi*(3*b-a))


def angle_checks():
    rng = np.random.default_rng(20261202)
    angles = rng.uniform(-pi,pi,size=(100000,3))
    coords = np.stack([np.cos(angles),np.sin(angles)],axis=-1)
    diffs = coords-np.roll(coords,1,axis=1)
    a = 1.0
    for b in [0, .1, .4, .6666666666666666, .7, .8, .9, 1]:
        energy = np.sum(diffs**2*np.array([a,b]),axis=(1,2))
        target = 8*pi*formula(a,b)
        assert energy.max()<=target+1e-12
        c = 1 if b<=2*a/3 else a/(3*b-a)
        s = sqrt(max(0,1-c*c))
        opt = np.array([[-1,0],[c,s],[c,-s]])
        ed = opt-np.roll(opt,1,axis=0)
        exact_trial = np.sum(ed**2*np.array([a,b]))
        assert abs(exact_trial-target)<1e-12
    print('PASS: 100,000 random unit triples per ratio and all analytic maximizing triples.')


def he_coefficients(n):
    # Probabilists' Hermite polynomial coefficients, low to high.
    if n==0: return [1]
    p,q=[1],[0,1]
    for j in range(1,n):
        r=[0]+q.copy()
        for i,v in enumerate(p): r[i]-=j*v
        p,q=q,r
    return q


def sector_hermite(m,n,lo,hi):
    # E[R^p] = 2^(p/2) Gamma(1+p/2), independent of uniform angle.
    acc=0.0
    for i,x in enumerate(he_coefficients(m)):
        if x==0: continue
        for j,y in enumerate(he_coefficients(n)):
            if y==0: continue
            ang,_ = quad(lambda z: cos(z)**i*sin(z)**j,lo,hi,
                         epsabs=2e-13,epsrel=2e-13)
            p=i+j
            acc+=x*y*2**(p/2)*gamma(1+p/2)*ang
    return acc/(2*pi*sqrt(factorial(m)*factorial(n)))


def sector_stability(a,b,t,theta,degree=8):
    intervals=[(-pi/2-theta,-pi/2+theta),(-pi/2+theta,pi/2),
               (pi/2,3*pi/2-theta)]
    coeffs=[]
    for total in range(1,degree+1):
        val=0.0
        for m in range(total+1):
            n=total-m
            val+=a**m*b**n*sum(sector_hermite(m,n,lo,hi)**2 for lo,hi in intervals)
        coeffs.append(val)
    return sum(t**(j+1)*v for j,v in enumerate(coeffs)), coeffs


def critical_checks():
    a=1.0
    b=2*a/3
    K=13*a*a/(6*pi*pi)
    g=2*pi*K/a
    target=169*a**3/(36*pi**3)
    print(f'Critical trial predicted cubic coefficient: {target:.12f}')
    print('t         trial gain/t^3     analytic omitted-tail bound/t^3')
    errs=[]
    for t in [.05,.02,.01,.005,.002,.001]:
        theta=acos(1-g*t)
        val,cs=sector_stability(a,b,t,theta)
        c=cos(theta)
        C=(a*(1+c)**2+3*b*(1-c*c))/(4*pi)
        B=(1-c*c)/(4*pi*pi)*(3*(a*a+b*b)*c*c+2*a*b*(1-c*c))
        assert abs(cs[0]-C)<2e-12 and abs(cs[1]-B)<2e-12
        gain=(val-asin(t*a)/pi)/t**3
        errs.append(abs(gain-target))
        print(f'{t:<9g} {gain:>16.10f} {t**6:>20.4g}')
    assert errs[-1]<.02 and errs[-1]<errs[0]
    print('PASS: sector Hermite moments and critical asymptotic numerical trend.')
    print('The omitted positive series tail is bounded mathematically by (ta)^9;')
    print('the floating-point angular integration itself has no interval certificate.')


def make_figure():
    rs=np.linspace(0,1,1001)
    vals=np.array([pi*formula(1,float(r)) for r in rs])
    masses=np.array([0 if r<=2/3 else acos(1/(3*r-1))/pi for r in rs])
    fig,axs=plt.subplots(1,2,figsize=(8.1,3.1),layout='constrained')
    axs[0].plot(rs,vals,lw=2.1,color='#204f77')
    axs[0].axhline(1,color='#777777',lw=.9,ls=':')
    axs[0].set_ylabel(r'$\pi C(a,b)/a$')
    axs[0].set_ylim(.99,1.14)
    axs[0].set_title('Optimal first-order value',fontsize=11)
    axs[1].plot(rs,masses,lw=2.1,color='#2b8074')
    axs[1].set_ylabel('Gaussian mass')
    axs[1].set_ylim(-.008,.36)
    axs[1].set_title('Third-cell mass',fontsize=11)
    for ax in axs:
        ax.axvline(2/3,color='#a36420',ls='--',lw=1)
        ax.set_xlabel(r'Spectral ratio $b/a$')
        ax.set_xlim(0,1)
        ax.set_xticks([0,1/3,2/3,1],['0','1/3','2/3','1'])
        ax.spines[['top','right']].set_visible(False)
        ax.grid(axis='y',alpha=.2)
    fig.savefig(HERE/'phase_diagram.pdf',bbox_inches='tight')
    plt.close(fig)
    print('Wrote phase_diagram.pdf.')


if __name__=='__main__':
    symbolic_checks()
    angle_checks()
    critical_checks()
    make_figure()
