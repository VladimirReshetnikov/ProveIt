#!/usr/bin/env python3
"""Exact certificates for the weighted-cover exponent budgets.

Uses only the Python standard library. Polynomial identities are checked by
coefficient comparison. Their nonnegativity follows from n >= 1 and
0 <= kappa <= 9*n, as proved in the report. Numerical examples supplement
those identities; they are not a universal proof or a Lean check.
"""

from fractions import Fraction
from pathlib import Path
import json


def tidy(p):
    return {m: c for m, c in p.items() if c}


def add(*polynomials):
    out = {}
    for p in polynomials:
        for monomial, coefficient in p.items():
            out[monomial] = out.get(monomial, 0) + coefficient
    return tidy(out)


def scale(k, p):
    return tidy({m: k * c for m, c in p.items()})


def mul(p, q):
    out = {}
    for (i, j), a in p.items():
        for (u, v), b in q.items():
            m = (i + u, j + v)
            out[m] = out.get(m, 0) + a * b
    return tidy(out)


def sub(p, q):
    return add(p, scale(-1, q))


one = {(0, 0): 1}
n1, n2, n3, n4 = ({(d, 0): 1} for d in range(1, 5))
kappa = {(0, 1): 1}
a = add(scale(1_500_000, n3), scale(25_000, n2), one)
b = scale(50_000, n2)
c = scale(400, n2)
d = scale(1_200, n2)
cost = mul(c, add(b, kappa))
loss = add(a, mul(d, add(b, kappa)))

cost_certificate = add(
    scale(69_996_400, n4),
    scale(3_600, sub(n4, n3)),
    scale(400, mul(n2, sub(scale(9, n1), kappa))),
)
loss_certificate = add(
    scale(38_464_199, n4),
    scale(1_510_800, sub(n4, n3)),
    scale(25_000, sub(n4, n2)),
    sub(n4, one),
    scale(1_200, mul(n2, sub(scale(9, n1), kappa))),
)
finite_certificate = add(
    scale(899_998_712, n4), scale(1_287, sub(n4, n1)), sub(n4, one)
)
real_certificate = add(scale(299_999_999, n4), sub(n4, one))

assert sub(scale(90_000_000, n4), cost) == cost_certificate
assert sub(scale(100_000_000, n4), loss) == loss_certificate
assert sub(
    scale(1_000_000_000, n4), add(scale(100_000_000, n4), scale(1_287, n1), one)
) == finite_certificate
assert sub(scale(400_000_000, n4), add(scale(100_000_000, n4), one)) == real_certificate

boundary_cases = 0
for n in range(1, 1001):
    for k in (0, 1, 9 * n - 1, 9 * n):
        q_cost = 400 * n**2 * (50_000 * n**2 + k)
        lambda_loss = (
            1_500_000 * n**3 + 25_000 * n**2 + 1
            + 1_200 * n**2 * (50_000 * n**2 + k)
        )
        assert q_cost <= 20_003_600 * n**4 <= 90_000_000 * n**4
        assert lambda_loss <= 61_535_801 * n**4 <= 100_000_000 * n**4
        boundary_cases += 1

# Exact rational interpolation examples, including zero gain, equality at
# tau=1, kappa=0, and choices in which either independent gain is smaller.
rational_cases = 0
for tau in (Fraction(1, 2), Fraction(1), Fraction(2)):
    lam, root_c, root_d, growth_b = Fraction(2), 2, 2, 1
    height = lam**root_d / tau**root_c
    assert height >= 1
    assert tau**root_c * height == lam**root_d
    for e0 in (Fraction(0), Fraction(1, 3), Fraction(3, 4), Fraction(1)):
        for k in (0, 1, 2):
            for r in (0, 3):
                q_cost = root_c * (growth_b + k)
                for spare in (0, 2):
                    s = q_cost + r + spare
                    gain = min(e0, tau)
                    lhs = gain**s * height**growth_b
                    rhs = e0**r * lam**(root_d * (growth_b + k)) * height**(-k)
                    assert lhs <= rhs
                    rational_cases += 1

result = {
    "status": "PASS",
    "universal_coefficient_identities": 4,
    "nonnegativity_assumptions": ["n >= 1", "0 <= kappa <= 9*n"],
    "boundary_examples": boundary_cases,
    "exact_rational_interpolation_examples": rational_cases,
    "analytic_input_lemmas_verified_by_this_script": False,
    "lean_refactor_compiled": False,
    "qualification": "Exact polynomial certificates plus sanity checks; not a Lean or full-proof verification.",
}
out = Path(__file__).with_name("exponent_results.json")
out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps(result, indent=2))
