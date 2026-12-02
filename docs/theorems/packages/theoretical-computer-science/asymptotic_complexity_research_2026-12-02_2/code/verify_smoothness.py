#!/usr/bin/env python3
"""Exact checks for smoothness_separation.tex.

These finite algebraic checks do not certify the imported lower bound or
the measure-theoretic argument. Run with Python 3 and SymPy.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import sympy as sp


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def multiindices(max_degree, dimension):
    for degree in range(max_degree + 1):
        yield from compositions(degree, dimension)


def forward_difference_monomial(alpha, beta):
    degree = sum(beta)
    value = 0
    for nu in itertools.product(*(range(b + 1) for b in beta)):
        weight = (-1) ** (degree - sum(nu))
        weight *= math.prod(math.comb(b, v) for b, v in zip(beta, nu))
        value += weight * math.prod(v ** a for v, a in zip(nu, alpha))
    return value


def check_forward_differences():
    checked = 0
    coefficient_sums = 0
    for dimension in range(1, 4):
        for degree in range(1, 7):
            for beta in compositions(degree, dimension):
                total_absolute_weight = sum(
                    math.prod(math.comb(b, v) for b, v in zip(beta, nu))
                    for nu in itertools.product(*(range(b + 1) for b in beta))
                )
                assert total_absolute_weight == 2 ** degree
                coefficient_sums += 1
                for alpha in multiindices(degree, dimension):
                    expected = math.prod(math.factorial(b) for b in beta) if alpha == beta else 0
                    assert forward_difference_monomial(alpha, beta) == expected
                    checked += 1
    return {"monomial_identities": checked, "coefficient_l1_identities": coefficient_sums}


def permanent(matrix):
    n = len(matrix)
    return sum(math.prod(matrix[i][p[i]] for i in range(n))
               for p in itertools.permutations(range(n)))


def check_translation():
    t = sp.Symbol("t")
    checked = []
    for n in (2, 3):
        xs = sp.symbols(f"x0:{n*n}")
        x = [list(xs[i*n:(i+1)*n]) for i in range(n)]
        a = [[sp.Rational(2 + i + j, 3 + i + 2*j) for j in range(n)] for i in range(n)]
        shifted = [[a[i][j] + t*x[i][j] for j in range(n)] for i in range(n)]
        highest = sp.Poly(sp.expand(permanent(shifted)), t).coeff_monomial(t**n)
        assert sp.expand(highest - permanent(x)) == 0
        checked.append({"matrix_order": n, "target_degree": n, "variables": n*n})
    return checked


def add_arrays(a, b, degree):
    return [sp.expand(a[i] + b[i]) for i in range(degree + 1)]


def mul_arrays(a, b, degree):
    return [sp.expand(sum(a[i] * b[k-i] for i in range(k + 1)))
            for k in range(degree + 1)]


def pow_array(a, power, degree):
    answer = [sp.Integer(1)] + [sp.Integer(0)]*degree
    for _ in range(power):
        answer = mul_arrays(answer, a, degree)
    return answer


def compose_gate(expr, formals, input_arrays, degree):
    base = {z: array[0] for z, array in zip(formals, input_arrays)}
    centered = [[sp.Integer(0)] + array[1:] for array in input_arrays]
    result = [sp.Integer(0)]*(degree + 1)
    for alpha in multiindices(degree, len(formals)):
        derivative = expr
        factorial = 1
        term = [sp.Integer(1)] + [sp.Integer(0)]*degree
        for z, k, a in zip(formals, alpha, centered):
            derivative = sp.diff(derivative, z, k)
            factorial *= math.factorial(k)
            term = mul_arrays(term, pow_array(a, k, degree), degree)
        coefficient = sp.simplify(derivative.subs(base) / factorial)
        result = add_arrays(result, [coefficient*v for v in term], degree)
    return [sp.simplify(v) for v in result]


def check_smooth_jets():
    t, x, y, z, w = sp.symbols("t x y z w")
    degree = 4
    inputs = [[sp.Integer(0), x, sp.Integer(0), sp.Integer(0), sp.Integer(0)],
              [sp.Integer(1), y, sp.Integer(0), sp.Integer(0), sp.Integer(0)]]
    # Local gate derivatives are exact; the logarithm is based at one.
    exp_jet = compose_gate(sp.exp(z), [z], [inputs[0]], degree)
    log_jet = compose_gate(sp.log(z), [z], [inputs[1]], degree)
    reciprocal_jet = compose_gate(1/z, [z], [inputs[1]], degree)
    binary = z*z + z*w + w**3
    composite_jet = compose_gate(binary, [z, w], [exp_jet, log_jet], degree)
    expected_expr = sp.exp(2*t*x) + sp.exp(t*x)*sp.log(1+t*y) + sp.log(1+t*y)**3
    expected = sp.series(expected_expr, t, 0, degree + 1).removeO().expand()
    recovered = sum(composite_jet[k]*t**k for k in range(degree + 1))
    assert sp.expand(expected-recovered) == 0
    assert sp.expand(sum(reciprocal_jet[k]*t**k for k in range(degree + 1)) -
                     sum((-y*t)**k for k in range(degree + 1))) == 0
    return {
        "degree": degree,
        "gates_checked": ["exp at 0", "log at 1", "reciprocal at 1", "binary polynomial composition"],
        "composite_degree_four_coefficient": str(composite_jet[4]),
    }


def check_counts_and_scale():
    overhead_checks = 0
    for d in range(1, 31):
        multiplication_cost = sum((k+1)+k for k in range(d+1))
        assert multiplication_cost == (d+1)**2
        for r in range(1, 13):
            monomials = math.comb(d+r, r)
            direct_cost = (r*d + (r-1)*monomials)*(d+1)**2 + 2*monomials*(d+1)
            claimed_bound = 4*(r+1)*(d+1)**2*monomials
            assert direct_cost <= claimed_bound
            overhead_checks += 1
        # Choose eta=1 and an exact rational t small enough for the grid.
        step = sp.Rational(1, 4*d)
        epsilon = step**d / (2**(d+1))
        assert 2**d * epsilon / step**d == sp.Rational(1, 2)
        eps_max = sp.Rational(1, 2**(d+1)*(2*d)**d)
        assert epsilon <= eps_max
    for n in range(2, 101):
        count = n*(2*n+1) + (n-1)*(2*n+1) + (2*n+1) + 2*n
        assert count == 4*n*n + 4*n
    return {"overhead_inequalities": overhead_checks, "scale_substitutions": 30,
            "kolmogorov_gate_counts": 99}


def main():
    report = {
        "status": "PASS",
        "method": "exact integer, rational and symbolic arithmetic",
        "forward_differences": check_forward_differences(),
        "highest_homogeneous_translation": check_translation(),
        "smooth_jet_composition": check_smooth_jets(),
        "counts_and_scale": check_counts_and_scale(),
        "limits": [
            "Does not verify the imported circuit lower bound.",
            "Does not replace the density-point or Kolmogorov theorem proofs.",
            "Does not estimate the coefficient-space separation constant.",
        ],
    }
    output = Path(__file__).resolve().parent.parent / 'checks' / 'smoothness_verification.json'
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
