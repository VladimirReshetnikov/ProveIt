#!/usr/bin/env python3
"""Exact checks for the spectral-support obstruction and determinant algebra."""
from pathlib import Path
import json
import sympy as s

ROOT = Path(__file__).resolve().parents[1]
t = s.symbols("t")
A = s.Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])
B = s.Matrix([[0, 0, 0], [0, 0, 0], [1, 0, 0]])
E = B-A
D = A**2*E+A*E*A+E*A**2
assert A**3 == s.zeros(3) and B**3 == s.zeros(3)
assert s.trace(D) == 3
assert s.trace(B**3-A**3-D) == -3
checks = [{"name": "endpoint_spectral_support_obstruction", "passed": True,
           "spectra": "{0}, {0}", "f": "z^3", "f_second_at_zero": 0,
           "trace_remainder": -3}]

# Exact mass identity for noncommuting finite endpoints, three even orders.
X = s.Matrix([[1, 2], [-1, 0]])
F = s.Matrix([[s.Rational(1, 2), -s.Rational(1, 3)], [1, s.Rational(1, 4)]])
for k in (2, 4, 6):
    curve = ((X+t*F)**k / s.factorial(k)).applyfunc(s.expand)
    highest = curve.applyfunc(lambda z: z.coeff(t, k))
    assert highest == F**k / s.factorial(k)
    checks.append({"name": "measure_mass_polynomial", "order": k,
                   "mass": str(s.trace(highest)), "passed": True})

# Independently expand the ordinary scalar determinant and compare its log
# coefficients with traces of noncommutative matrix powers.
w = s.Rational(5, 2)+s.I/3
T = F*(w*s.eye(2)-X).inv()
detpoly = s.expand((s.eye(2)-t*T).det())
# Formal logarithm of 1+u, truncated; avoids numerical matrix logarithms.
u = detpoly-1
logdet = s.series(sum((-1)**(j+1)*u**j/s.Integer(j)
                     for j in range(1, 7)), t, 0, 7).removeO().expand()
for j in range(1, 7):
    actual = s.simplify(logdet.coeff(t, j))
    expected = s.simplify(-s.trace(T**j)/j)
    assert s.simplify(actual-expected) == 0
    checks.append({"name": "log_relative_determinant_coefficient",
                   "degree": j, "passed": True})
report = {"title": "Exact supplemental algebra checks", "arithmetic": "SymPy exact rational complex",
          "checks": checks, "all_checks_passed": True,
          "scope": "Finite algebraic examples, not a formal proof or a priority certification."}
dest = ROOT / "verification" / "extensions.json"
dest.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
print(json.dumps({"output": str(dest), "checks": len(checks), "all_checks_passed": True}))
