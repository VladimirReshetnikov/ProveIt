#!/usr/bin/env python3
"""Reproducibility checks for matrix_current_continuum.tex.

Exact rational identities, exact symbolic derivatives, high-precision cusp
checks, and signed-radius LP comparisons with numerical dual checks.
The finite tests do not replace the proofs in the manuscript.
"""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
from math import floor, ceil, sqrt, pi, gamma
from pathlib import Path
import json
import collections

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import brentq, linprog

ROOT = Path(__file__).resolve().parent.parent


def exact_tent_checks():
    cases = 0
    for d in (1, 2, 3, 4):
        for seed in range(31):
            p = [Q(((7 * seed + 11 * i) % 39) - 19, 7) for i in range(d)]
            lower = [floor(x) for x in p]
            frac = [x - lo for x, lo in zip(p, lower)]
            mass = Q(0)
            first = [Q(0) for _ in p]
            second = Q(0)
            for bits in product((0, 1), repeat=d):
                w = Q(1)
                k = []
                for i, bit in enumerate(bits):
                    w *= frac[i] if bit else 1 - frac[i]
                    k.append(lower[i] + bit)
                mass += w
                for i in range(d):
                    first[i] += w * k[i]
                second += w * sum(x * x for x in k)
            assert mass == 1
            assert first == p
            assert second == sum(x * x for x in p) + sum(t * (1 - t) for t in frac)
            assert Q(0) <= second - sum(x * x for x in p) <= Q(d, 4)
            cases += 1
    t = sp.symbols('t', real=True)
    assert sp.integrate(t * t, (t, -sp.Rational(1, 2), sp.Rational(1, 2))) == sp.Rational(1, 12)
    assert 2 * sp.integrate(1-t, (t, 0, 1)) == 1
    return {'rational_point_cases': cases, 'cube_second_moment': '1/12', 'tent_integral': '1'}


def symbolic_derivative_checks():
    U, u, K, rho = sp.symbols('U u K rho', positive=True)
    checked = []
    for d in range(2, 9):
        for sig in (-1, 1):
            r = sp.Rational(d, d+1) * (U**(d+1)-u**(d+1))/K**d
            E = rho * sp.Rational(d, d+2) * (U**(d+2)-sig*u**(d+2))/K**d
            Up = u**(d-1)/U**(d-1)
            rp = sp.diff(r, U)*Up + sp.diff(r, u)*sig
            Ep = sp.diff(E, U)*Up + sp.diff(E, u)*sig
            expected_rp = d*u**(d-1)*(U-sig*u)/K**d
            assert sp.simplify(rp-expected_rp) == 0
            assert sp.simplify(Ep-rho*(U+sig*u)*rp) == 0
            expected_second = rho*K**d*(1+Up)/(d*u**(d-1)*(U-sig*u))
            assert sp.simplify(rho*(1+Up)/rp-expected_second) == 0
            checked.append({'d': d, 'side': sig})
    return {'exact_symbolic_cases': checked}


def radial_from_L(d, rho, L):
    kap = mp.pi**(mp.mpf(d)/2)/mp.gamma(mp.mpf(d)/2+1)
    K = (2*rho/kap)**(mp.mpf(1)/d)
    U = (K**d + L*abs(L)**(d-1))**(mp.mpf(1)/d)
    r = mp.mpf(d)/(d+1)/K**d * (U**(d+1)-abs(L)**(d+1))
    E = rho*mp.mpf(d)/(d+2)/K**d*(U**(d+2)-L*abs(L)**(d+1))
    return K, U, r, E


def cusp_checks():
    mp.mp.dps = 100
    output=[]
    for d in (2, 3, 4, 6):
        rho = mp.mpf(1)
        for sig in (-1, 1):
            rows=[]
            for exponent in (2, 3, 4, 5):
                L = sig*mp.power(10, -exponent)
                K,U,r,E = radial_from_L(d,rho,L)
                rc = mp.mpf(d)/(d+1)*K
                Ec = rho*mp.mpf(d)/(d+2)*K*K
                delta = r-rc
                coeff = rho*mp.mpf(d)/(d+1)*K**(mp.mpf(d-1)/d)
                quotient = (E-Ec-rho*K*delta)/(coeff*abs(delta)**(1+mp.mpf(1)/d))
                epp = rho*K**d*(1+(abs(L)/U)**(d-1))/(d*abs(L)**(d-1)*(U-L))
                pred = rho/d*K**(mp.mpf(d-1)/d)*abs(delta)**(-mp.mpf(d-1)/d)
                rows.append({'L':str(L),'energy_ratio':float(quotient),'curvature_ratio':float(epp/pred)})
            assert abs(rows[-1]['energy_ratio']-1) < 1e-4
            assert abs(rows[-1]['curvature_ratio']-1) < 1e-4
            output.append({'d':d,'side':sig,'checks':rows})
    return {'precision_decimal_digits':100,'asymptotic_checks':output}


def continuum_value(d, rho, r):
    kap = pi**(d/2)/gamma(d/2+1)
    K = (2*rho/kap)**(1/d)
    if r==0:
        return rho*d/(d+2)*(rho/kap)**(2/d)
    rc=d*K/(d+1)
    if abs(r-rc)<1e-13*max(1,rc):
        return rho*d/(d+2)*K*K
    def val(L):
        U=(K**d+L*abs(L)**(d-1))**(1/d)
        return d/(d+1)/K**d*(U**(d+1)-abs(L)**(d+1))-r
    lo=-K/2**(1/d)
    hi=max(K,r+K)
    while val(hi)<0:
        hi*=2
    L=brentq(val,lo,hi,xtol=1e-13,rtol=1e-13)
    U=(K**d+L*abs(L)**(d-1))**(1/d)
    return rho*d/(d+2)/K**d*(U**(d+2)-L*abs(L)**(d+1))


def lattice_lp(rho,r,B):
    counts=collections.Counter()
    for x in range(-B,B+1):
        for y in range(-B,B+1):
            s=x*x+y*y
            if s<=B*B:
                counts[s]+=1
    nodes=[0.0]
    caps=[1.0]
    for s,count in sorted(counts.items()):
        if s:
            nodes.extend((-sqrt(s),sqrt(s)))
            caps.extend((count/2,count/2))
    x=np.array(nodes)
    cap=np.array(caps)
    out=linprog(x*x,A_eq=np.vstack((np.ones_like(x),x)),b_eq=np.array([rho,rho*r]),
                bounds=list(zip(np.zeros_like(x),cap)),method='highs')
    if not out.success:
        raise RuntimeError(out.message)
    lam,v=out.eqlin.marginals
    discriminant=v*v+4*lam
    edge=0.0 if discriminant<=0 else max(abs((v-sqrt(discriminant))/2),abs((v+sqrt(discriminant))/2))
    if edge>=B-1e-7:
        raise RuntimeError('Insufficient enumeration radius for global dual certificate.')
    dual=lam*rho+v*rho*r-np.dot(cap,np.maximum(lam+v*x-x*x,0))
    residual=float(np.max(np.abs(np.array([out.x.sum(),x@out.x])-np.array([rho,rho*r]))))
    assert abs(dual-out.fun)<2e-7*max(1,abs(out.fun))
    assert residual<2e-7*max(1,rho,rho*r)
    return float(out.fun),{'lambda':float(lam),'v':float(v),'positive_support_bound':float(edge),
                           'enumeration_radius':B,'duality_gap':float(out.fun-dual),'moment_residual':residual}


def lp_checks():
    rows=[]
    sc=2/3*sqrt(2/pi)
    for rho in (0.25,1,4,16,64):
        for s in (0,.2,sc,.8,1.2):
            r=s*sqrt(rho)
            B=ceil(4*(sqrt(rho)+r+1))
            F,certificate=lattice_lp(rho,r,B)
            H=continuum_value(2,rho,r)
            normalized=(F-H)/rho
            assert -2/12-2e-7 <= normalized <= 2/4+2e-7
            rows.append({'rho':rho,'scaled_r':s,'r':r,'F_per_component':F,'H_per_component':H,
                         '(F-H)/rho':normalized,'certificate':certificate})
    return {'dimension':2,'cases':len(rows),'bracket':[-2/12,2/4],'checks':rows}


def sharpness_checks():
    one_dim=[]
    for q in range(8):
        rho=2*q+1
        F=sum(k*k for k in range(-q,q+1))
        H=Q(rho**3,12)
        assert H-F==Q(rho,12)
        one_dim.append({'q':q,'rho':rho,'H-F':str(H-F)})
    upper=[]
    for d in range(1,5):
        kap=pi**(d/2)/gamma(d/2+1)
        for rho in (1e-2,1e-4,1e-6):
            gap=d/4-d/(d+2)*kap**(-2/d)*rho**(2/d)
            upper.append({'d':d,'rho':rho,'(F-H)/N':gap,'limit':d/4})
    return {'exact_lower_cases':one_dim,'upper_approach':upper}


def main():
    report={'status':'passed','meaning':'Finite algebraic and numerical checks; general proof is in the manuscript.',
            'tent_identities':exact_tent_checks(),'derivatives':symbolic_derivative_checks(),
            'cusp':cusp_checks(),'lattice_comparisons':lp_checks(),'sharpness':sharpness_checks()}
    path=ROOT/'verification'/'verification_report.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'rational_tent_cases':report['tent_identities']['rational_point_cases'],
                      'symbolic_cases':len(report['derivatives']['exact_symbolic_cases']),
                      'cusp_sides':len(report['cusp']['asymptotic_checks']),
                      'numerically_checked_LPs':report['lattice_comparisons']['cases'],
                      'output':str(path)},indent=2))


if __name__=='__main__':
    main()
