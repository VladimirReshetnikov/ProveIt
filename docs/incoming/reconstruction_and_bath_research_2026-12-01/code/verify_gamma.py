#!/usr/bin/env python3
"""Exact algebra and independent quadrature checks for the new theorem.

These checks do not prove the probabilistic limits or the imported premise.
Run from any directory: python3 code/verify_gamma.py
"""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json
import math
import platform

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import gammaln, gamma
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'verification'
OUT.mkdir(exist_ok=True)
checks = []

def exact(name, expression):
    residual = sp.simplify(expression)
    passed = residual == 0
    checks.append({'name': name, 'kind': 'exact', 'residual': str(residual), 'passed': bool(passed)})
    assert passed, (name, residual)

a, k, y = sp.symbols('a k y', positive=True)
inverse = a**-2 * y * ((1-k/(a*y))**-2-1)
exact('inverse_square_additive_term', sp.limit(inverse, y, sp.oo)-2*k/a**3)
exact('inverse_square_weighted_b', sp.limit(a*a*inverse, y, sp.oo)-2*k/a)
m, C, H = sp.symbols('m C H', positive=True)
exact('rational_lower_comparison', a*m-C*m*m-a*m/(1+H*m)-m*m*(a*H-C-C*H*m)/(1+H*m))

s = sp.symbols('s', positive=True)
d = s*s
kap = (d-1)*(7*d+36*s+7)/(27*d*d)
T = (1+1/s)/3
F = sp.Rational(5,3)
c2 = d*(d-1)/2
c3 = d*(d-1)*(d-2)/6
exact('third_fixed_point', T-(T/s+(d-1)/(3*d)))
exact('fourth_fixed_point', F-(F/d+5*(d-1)/(3*d)))
exact('cubic_coefficient', 8*c2/s**5*T-sp.Rational(2,3)*c2/s**6*F+sp.Rational(14,9)*c3/s**6-kap)

p0,p1,p2 = sp.symbols('p0 p1 p2', real=True)
pv = (p0,p1,p2,1-p0-p1-p2)
orbit = list(permutations(pv))
diff2 = sum((p[0]-p[1])**2 for p in orbit)/24
info = 4*sum((p-sp.Rational(1,4))**2 for p in pv)
exact('symmetric_pair_variance_m_over_6', diff2-info/6)

# Independent exact finite unrolling in rational arithmetic.
for n in (1,2,7,30):
    gains = [Fraction(9+(j%5),10) for j in range(n)]
    bs = [Fraction(3+(j%3),7) for j in range(n)]
    terminal = Fraction(5,3)
    recursive = terminal
    for aj,bj in reversed(list(zip(gains,bs))):
        recursive = (recursive+bj)/(aj*aj)
    weight = Fraction(1)
    summed = Fraction(0)
    for aj,bj in zip(gains,bs):
        weight /= aj*aj
        summed += weight*bj
    direct = summed+weight*terminal
    checks.append({'name':f'exact_series_unrolling_{n}', 'kind':'rational', 'passed':recursive==direct})
    assert recursive == direct

# Direct quadrature, independent of the Gamma moment evaluation.
numeric = []
for theta in (0.15,0.5,1.0,2.5):
    for q in (0.0,0.5,1.0,2.0,4.0):
        # Integrate in log x to avoid singularities at zero.
        f = lambda z: math.exp((theta+q/2)*z-math.exp(z)-gammaln(theta))
        value, err = quad(f, -500, 7, epsabs=2e-10, epsrel=2e-10, limit=200)
        expected = math.exp(gammaln(theta+q/2)-gammaln(theta))
        rel = abs(value-expected)/max(1,abs(expected))
        passed = rel < 2e-8
        assert passed, (theta,q,value,expected)
        numeric.append({'theta':theta,'power_q':q,'quadrature':value,'gamma_formula':expected,
                        'absolute_error_estimate':err,'scaled_difference':rel,'passed':passed})

kap2=(7*2+36*math.sqrt(2)+7)/(27*4)
mu4=3/(2*math.sqrt(math.pi))+3/(math.pi**1.5)*math.asin(1/3)
result = {
    'scope':'Finite algebra, exact recursion, and quadrature only; not a formal proof.',
    'python':platform.python_version(), 'sympy':sp.__version__, 'scipy':scipy.__version__,
    'exact_checks':checks, 'quadrature_checks':numeric,
    'constants':{'kappa_d2':kap2,'mu4':mu4,'map_coefficient':mu4/math.sqrt(12)},
    'all_checks_passed':all(x['passed'] for x in checks+numeric)
}
(OUT/'gamma_checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'quadrature_checks':len(numeric),
                  'all_checks_passed':result['all_checks_passed'],'constants':result['constants']},indent=2))
