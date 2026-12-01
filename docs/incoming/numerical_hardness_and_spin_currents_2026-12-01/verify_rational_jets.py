#!/usr/bin/env python3
"""Exact checks for the finite-jet construction in robust_arithmetic_lower_bounds.

These checks validate algebraic identities and a compiler on finite examples.
They do not verify the imported circuit lower bound, compactness, Remez's
inequality, or the complete mathematical theorem. Requires Python 3 and SymPy.
"""
from __future__ import annotations

import json
from pathlib import Path
import sympy as sp


class Jets:
    """Truncated power series in t; coefficients are exact SymPy expressions."""

    def __init__(self, degree: int):
        self.degree = degree
        self.arithmetic_operations = 0

    def constant(self, value):
        return [sp.sympify(value)] + [sp.S.Zero] * self.degree

    def affine_input(self, center, variable):
        out = self.constant(center)
        if self.degree:
            out[1] = variable - center
            self.arithmetic_operations += 1
        return out

    def add(self, a, b):
        self.arithmetic_operations += self.degree + 1
        return [sp.cancel(x + y) for x, y in zip(a, b)]

    def sub(self, a, b):
        self.arithmetic_operations += self.degree + 1
        return [sp.cancel(x - y) for x, y in zip(a, b)]

    def mul(self, a, b):
        # At level k: k+1 products and k additions.
        self.arithmetic_operations += (self.degree + 1) ** 2
        return [sp.cancel(sum(a[j] * b[k-j] for j in range(k+1)))
                for k in range(self.degree+1)]

    def inverse(self, q):
        if q[0] == 0:
            raise ValueError("The selected center is a pole; choose another center.")
        # q[0] is independent of x and y. Its reciprocal is a real scalar
        # constant after the parameter has been fixed, exactly as in the proof.
        out = [sp.cancel(1/q[0])]
        for k in range(1, self.degree+1):
            self.arithmetic_operations += 2*k + 1
            out.append(sp.cancel(-out[0] * sum(q[j]*out[k-j]
                                               for j in range(1, k+1))))
        return out

    def div(self, a, b):
        return self.mul(a, self.inverse(b))

    def at_one(self, jet):
        self.arithmetic_operations += self.degree
        return sp.cancel(sum(jet))


def verify_clearing_rules():
    p, q, r, u = sp.symbols("p q r u", nonzero=True)
    pairs = {
        "addition": ((p*u+r*q, q*u), p/q+r/u),
        "subtraction": ((p*u-r*q, q*u), p/q-r/u),
        "multiplication": ((p*r, q*u), p*r/(q*u)),
        "division": ((p*u, q*r), (p/q)/(r/u)),
    }
    results = {}
    for name, ((num, den), target) in pairs.items():
        assert sp.cancel(num/den-target) == 0
        results[name] = True
    return results


def verify_high_degree_denominators():
    x, y, t = sp.symbols("x y t")
    target = x**3+x*y+2
    data = []
    for squarings in range(1, 8):
        jets = Jets(3)
        X, Y = jets.affine_input(0, x), jets.affine_input(0, y)
        one, two = jets.constant(1), jets.constant(2)
        F = jets.add(jets.add(jets.mul(jets.mul(X, X), X),
                              jets.mul(X, Y)), two)
        Q = jets.add(jets.add(X, Y), two)
        for _ in range(squarings):
            Q = jets.mul(Q, Q)
        Q = jets.add(one, Q)
        # This quotient has a denominator of degree 2^squarings. Its degree-3
        # jet nevertheless returns the target exactly, at cost linear in the
        # number of squarings, with no expansion of that denominator.
        output = jets.at_one(jets.div(jets.mul(F, Q), Q))
        assert sp.expand(output-target) == 0
        # Independent direct differentiation of the unexpanded denominator.
        denominator = 1+(2+t*(x+y))**(2**squarings)
        expected = [sp.diff(denominator, t, k).subs(t, 0)/sp.factorial(k)
                    for k in range(4)]
        assert all(sp.expand(a-b) == 0 for a, b in zip(Q, expected))
        data.append({"squarings": squarings,
                     "raw_denominator_degree": 2**squarings,
                     "retained_jet_degree": 3,
                     "compiler_arithmetic_operations": jets.arithmetic_operations,
                     "identity_verified": True})
    return data


def verify_degenerate_parameter_limit():
    x, y, t, e = sp.symbols("x y t epsilon")
    jets = Jets(3)
    X, Y = jets.affine_input(1, x), jets.affine_input(1, y)
    one, two, E = jets.constant(1), jets.constant(2), jets.constant(e)
    F = jets.add(jets.add(jets.mul(jets.mul(X, X), X), jets.mul(X, Y)), two)
    Q = jets.add(one, jets.mul(jets.add(X, Y), jets.add(X, Y)))
    R = jets.sub(X, Y)
    # Both numerator and denominator tend identically to zero. The quotient
    # remains meaningful and tends to F after the common scale is removed.
    numerator = jets.mul(E, jets.add(jets.mul(F, Q), jets.mul(E, R)))
    denominator = jets.mul(E, jets.add(Q, E))
    quotient_jet = jets.div(numerator, denominator)
    target = x**3+x*y+2
    coefficient_limits = [sp.limit(c, e, 0) for c in quotient_jet]
    assert sp.expand(sum(coefficient_limits)-target) == 0
    # Verify against exact differentiation at one fixed nonzero parameter.
    f_direct = (1+t*(x-1))**3+(1+t*(x-1))*(1+t*(y-1))+2
    q_direct = 1+(2+t*(x+y-2))**2
    r_direct = t*(x-y)
    rational = (f_direct*q_direct+sp.Rational(1, 7)*r_direct)/(q_direct+sp.Rational(1, 7))
    expected = [sp.cancel(sp.diff(rational, t, k).subs(t, 0)/sp.factorial(k))
                for k in range(4)]
    assert all(sp.cancel(a.subs(e, sp.Rational(1, 7))-b) == 0
               for a, b in zip(quotient_jet, expected))
    return {"common_vanishing_factor_handled": True,
            "all_coefficient_limits_correct": True,
            "independent_derivative_comparison": True,
            "retained_jet_degree": 3,
            "compiler_arithmetic_operations": jets.arithmetic_operations}


def main():
    result = {"status": "passed",
              "sympy_version": sp.__version__,
              "scope": "Finite exact algebraic checks only; not a formal proof of the papers.",
              "clearing_rules": verify_clearing_rules(),
              "high_degree_denominators": verify_high_degree_denominators(),
              "degenerate_parameter_limit": verify_degenerate_parameter_limit()}
    path = Path(__file__).with_name("rational_jet_results.json")
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
