#!/usr/bin/env python3
"""Independent symbolic and numerical checks, not a proof of the universal results.
Requires numpy, scipy, sympy, matplotlib. Run from this directory.
"""
import math
import csv
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.special import gamma, factorial
from numpy.polynomial.legendre import leggauss
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent


def symbolic_checks():
    L, M, c, d, t, a, h = sp.symbols('lambda mu c delta t a h', real=True)
    pi = sp.pi
    F = (L*(1+c)**2+3*M*(1-c*c))/(4*pi)
    B = 3*(L**2+M**2)*c*c*(1-c*c)/(4*pi*pi)+L*M*(1-c*c)**2/(2*pi*pi)
    cs = L/(3*M-L)
    assert sp.simplify(F.subs(c,cs)-9*M*M/(4*pi*(3*M-L))) == 0
    assert sp.simplify(F.subs(c,cs)-L/pi-(3*M-2*L)**2/(4*pi*(3*M-L))) == 0
    assert sp.simplify(sp.diff(F,c).subs(c,cs)) == 0
    assert sp.simplify(B.subs({c:sp.Rational(1,2),M:L})-9*L**2/(16*pi*pi)) == 0
    diff = t*(F-F.subs(c,1))+t*t*B
    cubic = sp.expand(diff.subs({M:2*L/3-h*t,c:1-a*t})).coeff(t,3)
    D = 13*L*L/(6*pi*pi)-3*h/(2*pi)
    assert sp.simplify(cubic-(D*a-L*a*a/(4*pi))) == 0
    assert sp.simplify(cubic.subs(a,2*pi*D/L)-pi*D*D/L) == 0
    assert sp.simplify((pi*D*D/L).subs(h,0)-169*L**3/(36*pi**3)) == 0
    # Independent direct expansion of the unit-circle variance polynomial.
    r=sp.symbols('r', real=True)
    q=sp.Rational(9,2)*(L+M)+3*(L-M)*r+(L-3*M)*r*r/2
    assert sp.simplify(q.subs(r,1)-8*L) == 0
    assert sp.simplify(q.subs(r,3*(L-M)/(3*M-L))-18*M*M/(3*M-L)) == 0
    print('Symbolic identities: PASS (nine exact SymPy assertions).')


def psi(lam, mu):
    return lam/math.pi if mu<=2*lam/3 else 9*mu*mu/(4*math.pi*(3*mu-lam))


def angle_checks():
    rng=np.random.default_rng(20261202)
    theta=rng.uniform(0,2*np.pi,(200000,3))
    x,y=np.cos(theta),np.sin(theta)
    T1=3*np.sum(x*x,axis=1)-np.sum(x,axis=1)**2
    T2=3*np.sum(y*y,axis=1)-np.sum(y,axis=1)**2
    print('\nUnit-circle triples (200,000 seeded random samples per weight):')
    print('mu/lambda  largest_sample  proved_optimum  constructed  gap')
    for mu in [0,0.25,0.5,2/3,0.7,0.8,0.9,1.0]:
        opt=psi(1,mu)
        sampled=np.max((T1+mu*T2)/(8*np.pi))
        c=1.0 if mu<=2/3 else 1/(3*mu-1)
        constructed=((1+c)**2+3*mu*(1-c*c))/(4*np.pi)
        assert sampled <= opt+1e-13
        assert abs(constructed-opt)<1e-13
        print(f'{mu:9.6f} {sampled:15.10f} {opt:15.10f} {constructed:12.10f} {opt-sampled:10.3g}')

# Normalized probabilists' Hermite polynomial coefficients in ordinary monomials.
def hcoeff(n):
    co=np.zeros(n+1)
    for j in range(n//2+1):
        m=n-2*j
        co[m]=(-1)**j*math.factorial(n)/(2**j*math.factorial(j)*math.factorial(m)*math.sqrt(math.factorial(n)))
    return co


def degree_energies(c, lam, mu, degree=12):
    # Angular integration by 96-point Gauss-Legendre; radial moments analytic.
    # Coefficients are not certified interval enclosures, so tail bounds alone
    # do not constitute rigorous floating-point certificates.
    al=math.acos(c)
    sectors=[(-math.pi/2, math.pi/2-al), (math.pi/2+al, 3*math.pi/2),
             (math.pi/2-al, math.pi/2+al)]
    nodes,weights=leggauss(96)
    result=np.zeros(degree+1)
    herm=[hcoeff(n) for n in range(degree+1)]
    radial=[2**(m/2)*gamma(1+m/2) for m in range(degree+1)]
    for lo,hi in sectors:
        th=lo+(hi-lo)*(nodes+1)/2
        ww=weights*(hi-lo)/(4*np.pi)
        cos,sin=np.cos(th),np.sin(th)
        # integral x^m y^n on the sector.
        mom=np.zeros((degree+1,degree+1))
        for m in range(degree+1):
            for n in range(degree+1-m):
                mom[m,n]=radial[m+n]*np.dot(ww,cos**m*sin**n)
        for q in range(1,degree+1):
            for i in range(q+1):
                j=q-i
                v=herm[i] @ mom[:i+1,:j+1] @ herm[j]
                result[q]+=lam**i*mu**j*v*v
    return result


def noise_checks():
    print('\nCritical perturbation, lambda=1: (N_t(P_c)-arcsin(t)/pi)/t^3')
    print('h       t         scaled_gain      limiting_gain    scaled_tail_bound')
    rows=[]
    for h in [0,0.2,0.4]:
        D=13/(6*np.pi**2)-3*h/(2*np.pi)
        assert D>0
        a=2*np.pi*D
        target=np.pi*D*D
        for t in [0.05,0.02,0.01,0.005,0.002,0.001]:
            c=1-a*t
            mu=2/3-h*t
            F=degree_energies(c,1,mu)
            B=3*(1+mu*mu)*c*c*(1-c*c)/(4*np.pi**2)+mu*(1-c*c)**2/(2*np.pi**2)
            assert abs(F[1]-((1+c)**2+3*mu*(1-c*c))/(4*np.pi)) < 1e-12
            assert abs(F[2]-B) < 1e-12
            # Subtract binary series degree by degree to avoid cancellation.
            binary=degree_energies(1,1,mu)
            delta=sum((F[q]-binary[q])*t**q for q in range(1,len(F)))
            scaled=delta/t**3
            tail=2*t**(len(F)-3)
            assert scaled>0
            print(f'{h:4.1f} {t:9.3g} {scaled:16.10g} {target:16.10g} {tail:16.4g}')
            rows.append([h,t,mu,c,scaled,target,tail])
        assert abs(rows[-1][4]-target)<0.002
    with open(OUT/'critical_noise_checks.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(['h','t','mu','c','scaled_gain','limiting_comparison_gain','scaled_analytic_tail_bound']);w.writerows(rows)
    print('Degree-one/two polar-integral checks and cubic-limit sanity checks: PASS.')


def make_figure():
    x=np.linspace(0,1,1001)
    opt=np.array([math.pi*psi(1,r) for r in x])
    c=np.ones_like(x)
    mask=x>2/3
    c[mask]=1/(3*x[mask]-1)
    angle=2*np.arccos(c)*180/np.pi
    fig,axs=plt.subplots(1,2,figsize=(9,3.3),constrained_layout=True)
    axs[0].plot(x,opt,lw=2.3,label='Optimal weighted energy')
    axs[0].axhline(1,ls='--',lw=1.1,color='gray',label='Binary optimum')
    axs[0].set(xlabel=r'Anisotropy $\mu/\lambda$',ylabel=r'$\pi\Psi(\lambda,\mu)/\lambda$',ylim=(.995,1.133))
    axs[0].legend(loc='upper left',fontsize=8)
    axs[1].plot(x,angle,lw=2.3)
    axs[1].set(xlabel=r'Anisotropy $\mu/\lambda$',ylabel='Third-cell aperture (degrees)',ylim=(-4,124))
    for ax in axs:
        ax.axvline(2/3,color='gray',lw=1,ls=':')
        ax.set_xticks([0,1/3,2/3,1],['0','1/3','2/3','1'])
        ax.grid(alpha=.2)
        ax.spines[['top','right']].set_visible(False)
    fig.savefig(OUT/'phase_diagram.pdf',metadata={'Title':'Anisotropic Gaussian propeller phase diagram'})
    plt.close(fig)

if __name__=='__main__':
    symbolic_checks()
    angle_checks()
    noise_checks()
    make_figure()
