#!/usr/bin/env python3
"""Exact finite diagnostics for the divided-difference research note.

Requires SymPy. These checks do not verify the accepted Crouzeix theorem,
nor replace the analytic proofs. They check polynomial identities, tensor
conventions, repeated-node sharpness examples, and the norm lower example.

Run: python verify_divided_differences.py
Optional: python verify_divided_differences.py --output checks.json
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import sympy as s


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, slots - 1):
            yield (first,) + tail


def zero_matrix(m):
    return all(s.simplify(v) == 0 for v in m)


def product(terms, n):
    out = s.eye(n)
    for term in terms:
        out = out * term
    return out


def monomial_dd(nodes, degree):
    k = len(nodes) - 1
    n = nodes[0].rows
    out = s.zeros(n)
    if degree < k:
        return out
    for alpha in compositions(degree - k, k + 1):
        out += product([a**p for a, p in zip(nodes, alpha)], n)
    return out


def simplex_integral_monomial(nodes, degree):
    """Independent exact integration of the matrix-polynomial integrand."""
    k = len(nodes) - 1
    n = nodes[0].rows
    if degree < k:
        return s.zeros(n)
    if k == 0:
        return nodes[0] ** degree
    ts = s.symbols(f't1:{k+1}', nonnegative=True)
    st = (1 - sum(ts)) * nodes[0]
    for tj, aj in zip(ts, nodes[1:]):
        st += tj * aj
    coefficient = s.factorial(degree) / s.factorial(degree - k)
    matrix = coefficient * st ** (degree - k)
    def integrate_entry(entry):
        entry = s.expand(entry)
        for i in range(k - 1, -1, -1):
            entry = s.integrate(entry, (ts[i], 0, 1 - sum(ts[:i])))
        return s.simplify(entry)
    return matrix.applyfunc(integrate_entry)


def polynomial_value(a, coeffs):
    n = a.rows
    out = s.zeros(n)
    for degree, coefficient in enumerate(coeffs):
        out += coefficient * a**degree
    return out


def polynomial_dd(nodes, coeffs):
    out = s.zeros(nodes[0].rows)
    for degree, coefficient in enumerate(coeffs):
        out += coefficient * monomial_dd(nodes, degree)
    return out


def vec(a):
    return s.Matrix([a[i, j] for j in range(a.cols) for i in range(a.rows)])


def tensor_monomial_dd(nodes, degree):
    k = len(nodes) - 1
    n = math.prod(a.rows for a in nodes)
    out = s.zeros(n)
    if degree < k:
        return out
    for alpha in compositions(degree - k, k + 1):
        out += s.kronecker_product(*[a**p for a, p in zip(nodes, alpha)])
    return out


def run():
    checks = []
    j3 = s.Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])
    i3 = s.eye(3)
    commuting = [2*i3 + j3, -i3 + j3**2, i3 + 3*j3 - j3**2]
    for a in commuting:
        for b in commuting:
            assert zero_matrix(a*b - b*a)
    count = 0
    for k in (0, 1, 2):
        for degree in range(0, 7):
            expected = monomial_dd(commuting[:k+1], degree)
            integrated = simplex_integral_monomial(commuting[:k+1], degree)
            assert zero_matrix(expected - integrated), (k, degree)
            count += 1
    checks.append({'name': 'operator_Hermite_Genocchi_polynomial_identity',
                   'status': 'pass', 'exact_cases': count,
                   'orders': [0, 1, 2], 'degrees': [0, 1, 2, 3, 4, 5, 6]})

    j = s.Matrix([[0, 2], [0, 0]])
    for k in range(11):
        evaluated = monomial_dd([j]*(k+1), k+1) / s.factorial(k+1)
        assert evaluated == j / s.factorial(k)
        eigs = (evaluated.H * evaluated).eigenvals()
        assert s.Rational(4, int(s.factorial(k)**2)) in eigs
    checks.append({'name': 'sharp_constant_two_repeated_node_examples',
                   'status': 'pass', 'exact_orders': list(range(11)),
                   'ratio': '2 at every checked order; symbolic proof in paper'})

    d = (s.kronecker_product(s.eye(2), j) +
         s.kronecker_product(j.T, s.eye(2))) / 2
    eigs = (d.H*d).eigenvals()
    assert eigs == {s.Integer(0): 2, s.Integer(2): 2}
    e = s.eye(2)/s.sqrt(2)
    assert (j*e+e*j)/2 == j/s.sqrt(2)
    checks.append({'name': 'Frechet_Frobenius_sqrt_two_lower_example',
                   'status': 'pass', 'squared_singular_values': [0, 0, 2, 2],
                   'exact_norm': 'sqrt(2)'})

    a = s.Matrix([[1, 2+s.I, 0], [0, -1, 1], [s.I, 0, 2]])
    b = s.Matrix([[s.I, 1], [2, 1-s.I]])
    x = s.Matrix([[1, s.I], [2, -1], [1+s.I, 3]])
    coeffs = [1, 2, -1, s.I, s.Rational(1, 3)]
    la = s.kronecker_product(s.eye(2), a)
    rb = s.kronecker_product(b.T, s.eye(3))
    kernel = polynomial_dd([la, rb], coeffs)
    left = polynomial_value(a, coeffs)*x - x*polynomial_value(b, coeffs)
    right = kernel*vec(a*x-x*b)
    assert zero_matrix(vec(left)-right)
    assert zero_matrix(rb*vec(x) - vec(x*b))
    wrong_rb = s.kronecker_product(b.H, s.eye(3))
    assert not zero_matrix(wrong_rb*vec(x) - vec(x*b))
    checks.append({'name': 'rectangular_complex_quasicommutator_and_transpose',
                   'status': 'pass', 'base_dimensions': [3, 2],
                   'negative_control': 'adjoint in place of transpose fails'})

    nodes = [s.Matrix([[1, 2], [0, -1]]), commuting[0],
             s.Matrix([[s.I, 1], [2, -s.I]])]
    u1 = s.Matrix([1, s.I]); v1 = s.Matrix([1, 2, -1])
    u2 = s.Matrix([0, 1, s.I]); v2 = s.Matrix([2, 1])
    e1, e2 = u1*v1.H, u2*v2.H
    xx, yy = s.Matrix([1, 3]), s.Matrix([1, -s.I])
    ordered = s.zeros(2)
    for alpha in compositions(2, 3):
        ordered += nodes[0]**alpha[0]*e1*nodes[1]**alpha[1]*e2*nodes[2]**alpha[2]
    q = tensor_monomial_dd(nodes, 4)
    bra = s.kronecker_product(xx, v1, v2)
    ket = s.kronecker_product(u1, u2, yy)
    assert s.simplify((xx.H*ordered*yy)[0] - (bra.H*q*ket)[0]) == 0
    checks.append({'name': 'rank_one_tensor_contraction_identity',
                   'status': 'pass', 'order': 2, 'monomial_degree': 4,
                   'base_dimensions': [2, 3, 2]})

    noncommuting = [j, j.T]
    contour_polynomial = monomial_dd(noncommuting, 3)
    simplex_polynomial = simplex_integral_monomial(noncommuting, 3)
    discrepancy = contour_polynomial-simplex_polynomial
    assert discrepancy == (j*j.T - j.T*j)/2
    assert not zero_matrix(discrepancy)
    checks.append({'name': 'commutativity_hypothesis_negative_control',
                   'status': 'pass',
                   'discrepancy': 'one half of the commutator for f(z)=z^3'})

    return {'status': 'all_exact_checks_passed',
            'sympy_version': s.__version__,
            'scope': 'Finite exact diagnostics, not formal verification or a proof of the source theorem.',
            'checks': checks}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = run()
    text = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(text + '\n', encoding='utf-8')
    print(text)
