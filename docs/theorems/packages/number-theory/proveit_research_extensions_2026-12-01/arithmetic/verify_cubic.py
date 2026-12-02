#!/usr/bin/env python3
"""Exact finite checks for cubic rank-fluctuation formulas.

These checks validate finite algebra and displayed constants. They are not a
proof of arithmetic realization, analytic limits, or a Lean formalization.
Run: python3 verify_cubic.py [--max-n 6]
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
import time

import mpmath as mp
import sympy as sp


def pow2(n: int) -> F:
    return F(2**n) if n >= 0 else F(1, 2**(-n))


def P(n: int) -> F:
    return prod((1-pow2(-i) for i in range(1, n+1)), start=F(1))


def E(n: int) -> F:
    return prod((1-pow2(-2*i) for i in range(1, n+1)), start=F(1))


CORE = {
    0: {6:F(1,16), -6:F(1,16), 2:F(7,16), -2:F(7,16)},
    1: {4:F(1,16), -4:F(1,16), 2:F(1,4), -2:F(1,4), 0:F(3,8)},
    2: {2:F(1,4), -2:F(1,4), 0:F(1,2)},
    3: {1:F(1,2), -1:F(1,2)},
}


def matrix_counts(t: int) -> tuple[int,...]:
    return (1, 7*(t-1), 7*(t-1)*(t-2), (t-1)*(t-2)*(t-4))


def finite_law(n: int) -> dict[int,F]:
    """Exact W=sum(-1)^f distribution for f=uniform quadratic + xyz, f(0)=0."""
    m = n-3
    sym = defaultdict(F)
    for h in range(m%2, m+1, 2):
        s = (m-h)//2
        ph = pow2(-h*(h-1)//2)*P(m)/(P(h)*E(s))
        t = 2**h
        assert sum(matrix_counts(t)) == t**3
        for d, count in enumerate(matrix_counts(t)):
            if not count:
                continue
            pd = F(count, t**3)
            compat = pow2(d-h)
            sym[0] += ph*pd*(1-compat)
            for z, pz in CORE[d].items():
                sym[(2**(m-s))*z] += ph*pd*compat*pz
    assert sum(sym.values()) == 1
    law = {w: p*(1+F(w,2**n)) for w,p in sym.items() if p}
    assert sum(law.values()) == 1
    assert all(p >= 0 for p in law.values())
    return law


def truth_mask(n: int, indices: tuple[int,...]) -> int:
    return sum(1 << x for x in range(2**n)
               if all((x >> i)&1 for i in indices))


def enumerate_law(n: int) -> Counter:
    """Exhaust all zero-constant quadratics, using a Gray-code truth table."""
    monomials = [(i,) for i in range(n)]
    monomials += [(i,j) for i in range(n) for j in range(i+1,n)]
    masks = [truth_mask(n, inds) for inds in monomials]
    value = truth_mask(n, (0,1,2))
    hist = Counter({2**n-2*value.bit_count(): 1})
    for i in range(1, 2**len(masks)):
        flip = (i & -i).bit_length()-1
        value ^= masks[flip]
        hist[2**n-2*value.bit_count()] += 1
    return hist


def symbolic_checks():
    t = sp.symbols('t', positive=True)
    result = []
    def moment_functional(polynomial):
        p = sp.Poly(polynomial, t)
        return sum(coeff*prod(1+2**i for i in range(1, deg[0]+1))
                   for deg, coeff in p.terms())
    for m in range(1, 9):
        core = [sum(sp.Rational(p.numerator,p.denominator)*z**(2*m)
                    for z,p in CORE[d].items()) for d in range(4)]
        N = [1,7*(t-1),7*(t-1)*(t-2),(t-1)*(t-2)*(t-4)]
        tm = sp.expand(sp.Rational(1,2**(3*m))*t**(m-4)
                       *sum(2**d*N[d]*core[d] for d in range(4)))
        assert sp.Poly(tm,t).degree() <= m-1
        value = sp.factor(moment_functional(tm))
        result.append({'order':2*m,'conditional_polynomial':str(tm),
                       'limiting_moment':str(value)})
    assert [x['limiting_moment'] for x in result[:4]] == ['1','3','15','1845/16']
    nonzero = sp.expand(t**(-4)*(1+sp.Rational(5,4)*7*(t-1)
                          +14*(t-1)*(t-2)+8*(t-1)*(t-2)*(t-4)))
    assert sp.simplify(nonzero-(8/t-42/t**2+sp.Rational(315,4)/t**3
                               -sp.Rational(175,4)/t**4)) == 0
    coefficients=[F(8),F(-42),F(315,4),F(-175,4)]
    B=[F(1),F(2,3),F(8,15),F(64,135)]
    PP=[F(1),F(1,2),F(3,8),F(21,64)]
    assert sum(c*b for c,b in zip(coefficients,B))/2 == F(17,27)
    assert sum(c/p for c,p in zip(coefficients,PP))/2 == F(1,3)
    return result


def limiting_laws():
    mp.mp.dps=80
    C=mp.fprod(1-mp.mpf(2)**(-(2*i-1)) for i in range(1,301))
    A=mp.fprod(1-mp.mpf(2)**(-i) for i in range(1,301))
    Delta=A*C
    output={'C':mp.nstr(C,50),'A':mp.nstr(A,50),'Delta':mp.nstr(Delta,50),
            'laws':[], 'total_variation':mp.nstr(mp.mpf(17)/27+Delta/3,50)}
    for eps in [0,1]:
        atoms=defaultdict(lambda:mp.mpf(0))
        moments=[mp.mpf(0) for _ in range(4)]
        nullity_total=mp.mpf(0)
        for h in range((eps-3)%2,61,2):
            pp=mp.fprod(1-mp.mpf(2)**(-i) for i in range(1,h+1))
            ph=C*mp.mpf(2)**(-h*(h-1)//2)/pp
            nullity_total += ph
            t=2**h
            for d,count in enumerate(matrix_counts(t)):
                if not count:continue
                pd=mp.mpf(count)/t**3
                compat=mp.mpf(2)**(d-h)
                atoms[(0,0)] += ph*pd*(1-compat)
                for z,p in CORE[d].items():
                    mass=ph*pd*compat*mp.mpf(p.numerator)/p.denominator
                    if z==0:
                        atoms[(0,0)] += mass
                        continue
                    sign=1 if z>0 else -1
                    az=abs(z)
                    twos=0
                    while az%2==0:
                        az//=2
                        twos+=1
                    exponent_twice=h-3+2*twos
                    atoms[(sign*az,exponent_twice)] += mass
                    x=mp.mpf(z)*mp.mpf(2)**(mp.mpf(h-3)/2)
                    for j in range(4):moments[j] += mass*x**(2*j+2)
        expected_zero=mp.mpf(10)/27+(-1)**eps*Delta/3
        assert abs(nullity_total-1) < mp.mpf('1e-70')
        assert abs(sum(atoms.values())-1) < mp.mpf('1e-70')
        assert abs(atoms[(0,0)]-expected_zero) < mp.mpf('1e-70')
        for got,expected in zip(moments,[1,3,15,mp.mpf(1845)/16]):
            assert abs(got-expected) < mp.mpf('1e-65')
        serial=[]
        for (odd,power),mass in atoms.items():
            if mass < mp.mpf('1e-18'):continue
            value=mp.mpf(odd)*mp.mpf(2)**(mp.mpf(power)/2)
            serial.append({'odd_part':odd,'power_of_sqrt2':power,
                           'value':float(value),'probability':float(mass),
                           'probability_decimal':mp.nstr(mass,40)})
        serial.sort(key=lambda x:x['value'])
        output['laws'].append({'parity':eps,'zero_mass':mp.nstr(expected_zero,50),
                               'moments':list(map(lambda x:mp.nstr(x,40),moments)),
                               'atoms_above_1e-18':serial})
    return output


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=6)
    args=parser.parse_args()
    started=time.perf_counter()
    report={'scope':'Exact finite Boolean checks; no arithmetic rank computations.',
            'finite_checks':[], 'symbolic_moments':symbolic_checks()}
    for n in range(3,args.max_n+1):
        hist=enumerate_law(n)
        total=sum(hist.values())
        predicted=finite_law(n)
        actual={w:F(c,total) for w,c in hist.items()}
        assert actual == predicted, (n,actual,predicted)
        D=2**n
        moments={p:sum(F(c,total)*F(w**p,D**(p//2)) for w,c in hist.items())
                 for p in [2,4,6,8]}
        assert moments[2] == 1
        assert moments[4] == 3-F(2,D)
        assert moments[6] == 15-F(30,D)+F(16,D**2)
        assert moments[8] == F(1845,16)-F(630,D)+F(1008,D**2)-F(512,D**3)
        report['finite_checks'].append({'n':n,'quadratics_enumerated':total,
                                       'signed_sum_histogram':dict(sorted(hist.items())),
                                       'moments':{str(p):str(v) for p,v in moments.items()},
                                       'exact_mixture_matches':True})
    report['limiting_laws']=limiting_laws()
    report['elapsed_seconds']=round(time.perf_counter()-started,4)
    report['all_checks_passed']=True
    path=Path(__file__).with_name('verification.json')
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'all_checks_passed':True,
                      'quadratics_enumerated':sum(x['quadratics_enumerated'] for x in report['finite_checks']),
                      'limiting_moments':[x['limiting_moment'] for x in report['symbolic_moments']],
                      'zero_masses':[x['zero_mass'] for x in report['limiting_laws']['laws']],
                      'elapsed_seconds':report['elapsed_seconds']},indent=2))


if __name__ == '__main__':
    main()
