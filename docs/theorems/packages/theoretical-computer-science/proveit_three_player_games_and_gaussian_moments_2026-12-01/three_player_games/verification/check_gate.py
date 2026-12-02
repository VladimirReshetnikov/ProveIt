#!/usr/bin/env python3
"""Exact certificates for the cubic rational-equilibrium gate.

This checks symbolic identities and parameter-uniform inequalities, not a
numerical search for equilibria.  The infinite-descent and KKT arguments are
given in independent_audit.md; this script is not a proof-assistant artifact.
Requires SymPy.  Run from any directory; report is saved beside this file.
"""
from __future__ import annotations

import json
from pathlib import Path
import sympy as s

a, b, c, q = s.symbols('a b c q', real=True)
k = s.symbols('k', integer=True, positive=True)
t = s.symbols('t', nonnegative=True)
gate = -a**2/s.Integer(2) - c**2 + a*b**2 + c*a**2 - b**2 + b*q
ga, gb, gc = (s.diff(gate, x) for x in (a, b, c))
assert s.expand(ga + a*gc - (b**2+a**3-a)) == 0
assert s.expand(gb.subs({a: 0, b: 0})-q) == 0
assert s.expand(gc.subs(c, a**2/2)) == 0

ell, high = s.Rational(3, 4)/k, s.Rational(5, 4)/k
delta = s.Rational(1, 64)/k
M = 20*k
assert s.simplify(10/(2*M) - 1/(4*k)) == 0
assert s.simplify(2*M/k) == 40

# Each boundary quantity bounds the outward derivative from above.
# All are strictly negative for every integer k >= 5.
bounds = {
    'a_positive_boundary': -ell*(1-2*high)+high**2,
    'c_positive_boundary': -2*ell+high**2,
    'b_positive_boundary': -2*(1-high)*ell+delta,
}
denominators = {
    'a_positive_boundary': 16*k**2,
    'c_positive_boundary': 16*k**2,
    'b_positive_boundary': 64*k**2,
}
certificates = {}
for name, expr in bounds.items():
    positive_numerator = s.expand(s.cancel(-expr*denominators[name]))
    shifted = s.Poly(positive_numerator.subs(k, 5+t), t)
    assert shifted.TC() > 0
    assert all(coef >= 0 for coef in shifted.all_coeffs())
    certificates[name] = {
        'outward_derivative_bound': str(s.factor(expr)),
        'positive_denominator': str(denominators[name]),
        'negated_numerator_at_k_equals_5_plus_t': str(shifted.as_expr()),
        'validity': 'all real t >= 0, hence all integers k >= 5',
    }

# At a negative boundary, inward positivity for a and c is immediate;
# for b the inward lower bound is the negation of its positive-boundary bound.
assert s.factor(1-2*high) == (2*k-5)/(2*k)
assert s.simplify(2*(1-high)*ell-delta+bounds['b_positive_boundary']) == 0

# Standard rational elliptic-curve point -> area-one right triangle identity.
x, y = s.symbols('x y')
A, B, C = (x*x-1)/y, 2*x/y, (x*x+1)/y
assert s.cancel(A*A+B*B-C*C) == 0
assert s.cancel(A*B/2 - x*(x*x-1)/y**2) == 0

# Algebraic step in Fermat's infinite descent.
w, z = s.symbols('w z')
r, u = (w+z)/2, (w-z)/2
assert s.expand(r*r+u*u-(w*w+z*z)/2) == 0
assert s.expand(r*u/2-(w*w-z*z)/8) == 0

# Homogenization produces a derivative correction common to every action.
p, v = s.symbols('p v')
T = p+v
F = 7+2*p+3*v+5*p*p+7*p*v+11*p*p*v
parts = [sum(coef*p**i*v**j for (i,j),coef in s.Poly(F,p,v).terms()
             if i+j == degree) for degree in range(4)]
H = sum(T**(3-degree)*parts[degree] for degree in range(4))
diff = s.diff(H,p)-s.diff(H,v) - (s.diff(F,p)-s.diff(F,v))
assert s.expand(diff.subs(v,1-p)) == 0

report = {
    'status': 'PASS',
    'scope': 'Exact algebraic certificates; mathematical KKT and descent proofs audited separately.',
    'sympy_version': s.__version__,
    'gate_gradient': [str(ga), str(gb), str(gc)],
    'elliptic_eliminant': str(s.expand(ga+a*gc)),
    'mass_gap_certificate': {'empty_pair_derivative_at_least': 40,
                             'active_derivative_at_most': 5,
                             'mass_deviation_at_most': '1/(4*k)'},
    'boundary_certificates': certificates,
    'parameter_range': 'k >= 5; each quadratic Q has coefficient l1 norm <= 1/(64*k)',
    'fermat_identities': 'PASS',
    'homogenization_example': 'PASS (general argument in audit)',
    'formalized': False,
}
out = Path(__file__).resolve().with_name('exact_certificates.json')
out.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
print(json.dumps(report, indent=2))
