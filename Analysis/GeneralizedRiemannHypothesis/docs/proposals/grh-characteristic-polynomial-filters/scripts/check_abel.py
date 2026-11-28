#!/usr/bin/env python3
"""Independent numerical sanity checks, not a proof of the Abel/filter results.

L-values are evaluated from Hurwitz zeta. The discrepancy integral is evaluated
independently by exact integration on each unit interval up to K. The omitted
tail has the rigorous analytic upper bound recorded in the report; floating
point evaluation itself is not interval-certified.
"""
import cmath
import json
import math
from pathlib import Path
import mpmath as mp
mp.mp.dps = 50

CHARACTERS = {
    'principal_mod_1': ([1], 1),
    'quadratic_mod_4': ([1, 0, -1, 0], 0),
    'quartic_mod_5': ([1, 1j, -1j, -1, 0], 0),
    'principal_mod_6': ([1, 0, 0, 0, 1, 0], 1),
}
POINTS = [0.5 + 0.7j, 0.75 + 3j, 1 + 0j, 1.25 + 2j, 1.5 + 0j, 2.2 + 1j]
K = 12000
ell = 2.0

def as_pair(z):
    return [float(z.real), float(z.imag)]

def l_value(a, s):
    n = len(a)
    sm = mp.mpc(s)
    return complex(mp.power(n, -sm) * sum(mp.mpc(z) * mp.zeta(sm, mp.mpf(r)/n)
               for r, z in enumerate(a, 1) if z))

def regular_l(a, delta, s):
    kap = sum(a) / len(a)
    if s == 1 and delta == 1:
        return complex(kap)
    if s == 1:  # Individual Hurwitz terms have poles; cancel via digamma.
        n = len(a)
        return complex(-sum(mp.mpc(z) * mp.digamma(mp.mpf(r)/n)
                   for r,z in enumerate(a, 1) if z) / n)
    return (s-delta)/s * l_value(a, s)

def check_one(name, a, delta, s):
    n = len(a)
    kap = complex(sum(a)/n)
    prefix = [0j]
    for v in a:
        prefix.append(prefix[-1] + v)
    def discrepancy(j):
        r = j % n
        return prefix[r] - kap*r
    M = math.ceil(3*n*math.exp(ell))
    finite = sum(a[(j-1)%n]*cmath.exp(-s*math.log(j)) for j in range(1,M+1))
    integ = 0j
    for j in range(M, K):
        J0 = (cmath.exp(-s*math.log(j))-cmath.exp(-s*math.log(j+1)))/s
        if s == 1:
            J1 = math.log((j+1)/j)
        else:
            J1 = (cmath.exp((1-s)*math.log(j+1))-cmath.exp((1-s)*math.log(j)))/(1-s)
        integ += discrepancy(j)*J0 - kap*(J1-j*J0)
    zM = cmath.exp(-s*math.log(M))
    rhs = (s-delta)/s * (finite-discrepancy(M)*zM) + (s-delta)*integ + kap*M*zM/s
    lhs = regular_l(a,delta,s)
    bound = 2*n*abs(s-delta)*K**(-s.real)/s.real
    error = abs(lhs-rhs)
    # The numerical tolerance covers floating-point summation, not theorem error.
    passed = error <= bound+2e-8
    assert passed, (name,s,error,bound)
    assert abs(lhs) <= 324*ell
    return {'character':name,'s':as_pair(s),'cutoff_M':M,'integration_endpoint_K':K,
            'regular_L':as_pair(lhs),'truncated_Abel_rhs':as_pair(rhs),
            'absolute_discrepancy':error,'analytic_tail_bound':bound,'passed':passed}

if __name__ == '__main__':
    result={'status':'supporting numerical sanity check; not a proof or interval certificate',
            'formula':'regularized truncated Abel identity from research report',
            'ell':ell,'cases':[check_one(name,a,delta,s)
               for name,(a,delta) in CHARACTERS.items() for s in POINTS]}
    out=Path(__file__).with_name('abel_checks.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'cases':len(result['cases']),'passed':all(x['passed'] for x in result['cases']),
                      'output':str(out)},indent=2))
