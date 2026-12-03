#!/usr/bin/env python3
"""Exact finite checks for the low-rank Gaussian complexity reductions.

This is a reference implementation of the reductions, not an implementation of
the assumed fast matrix-multiplication algorithms.  It uses fractions, a small
reverse-mode arithmetic tape, and truncated series modulo t**3.  No floating
point arithmetic occurs in the identities being checked.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import random


@dataclass(frozen=True)
class Jet:
    """A scalar in Q[t]/(t^3), represented by ordinary coefficients."""

    c0: F = F(0)
    c1: F = F(0)
    c2: F = F(0)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Jet) else Jet(F(x))

    def __add__(self, other):
        b = self.coerce(other)
        return Jet(self.c0+b.c0, self.c1+b.c1, self.c2+b.c2)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.c0, -self.c1, -self.c2)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        b = self.coerce(other)
        return Jet(self.c0*b.c0,
                   self.c0*b.c1+self.c1*b.c0,
                   self.c0*b.c2+self.c1*b.c1+self.c2*b.c0)

    __rmul__ = __mul__

    def reciprocal(self):
        if not self.c0:
            raise ZeroDivisionError('A jet is invertible only if c0 is nonzero')
        return Jet(1/self.c0, -self.c1/self.c0**2,
                   self.c1**2/self.c0**3-self.c2/self.c0**2)

    def __truediv__(self, other):
        return self * self.coerce(other).reciprocal()

    def __rtruediv__(self, other):
        return self.coerce(other) / self


class Tape:
    """Reverse AD on a scalar arithmetic straight-line program over jets."""

    def __init__(self):
        self.values = []
        self.parents = []
        self.arithmetic_gates = 0

    def node(self, value, parents=()):
        i = len(self.values)
        self.values.append(Jet.coerce(value))
        self.parents.append(tuple(parents))
        return Var(self, i)

    def backward(self, output):
        adjoints = [Jet() for _ in self.values]
        adjoints[output.index] = Jet(F(1))
        for i in range(len(self.values)-1, -1, -1):
            for parent, derivative in self.parents[i]:
                adjoints[parent] = adjoints[parent] + adjoints[i]*derivative
        return adjoints


@dataclass(frozen=True)
class Var:
    tape: Tape
    index: int

    @property
    def value(self):
        return self.tape.values[self.index]

    def coerce(self, other):
        if isinstance(other, Var):
            assert self.tape is other.tape
            return other
        return self.tape.node(other)

    def __add__(self, other):
        b = self.coerce(other)
        self.tape.arithmetic_gates += 1
        return self.tape.node(self.value+b.value,
                              ((self.index, Jet(F(1))),
                               (b.index, Jet(F(1)))))

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        b = self.coerce(other)
        self.tape.arithmetic_gates += 1
        return self.tape.node(self.value*b.value,
                              ((self.index, b.value), (b.index, self.value)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.coerce(other)
        self.tape.arithmetic_gates += 1
        inv = b.value.reciprocal()
        return self.tape.node(self.value*inv,
                              ((self.index, inv),
                               (b.index, -self.value*inv*inv)))

    def __rtruediv__(self, other):
        return self.coerce(other) / self


def transpose(a):
    return [list(x) for x in zip(*a)]


def matmul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def eye_plus(a):
    return [[a[i][j]+int(i == j) for j in range(len(a))]
            for i in range(len(a))]


def determinant(a):
    """No-pivot elimination: our constant matrices are positive definite."""
    a = [row[:] for row in a]
    value = 1
    for k in range(len(a)):
        pivot = a[k][k]
        value = value*pivot
        for i in range(k+1, len(a)):
            factor = a[i][k]/pivot
            for j in range(k+1, len(a)):
                a[i][j] = a[i][j] - factor*a[k][j]
    return value


def inverse(a):
    n = len(a)
    zero = a[0][0]*0
    a = [row[:] + [zero+int(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for k in range(n):
        pivot = a[k][k]
        a[k] = [x/pivot for x in a[k]]
        for i in range(n):
            if i != k:
                factor = a[i][k]
                a[i] = [a[i][j]-factor*a[k][j] for j in range(2*n)]
    return [row[n:] for row in a]


def random_matrix(rng, n, m):
    return [[F(rng.randint(-4, 4), rng.randint(1, 5)) for _ in range(m)]
            for _ in range(n)]


def verify_scalar_recovery(a, b, delta):
    m, inner = len(a), len(b)
    assert len(a[0]) == inner and len(b[0]) == m
    r = 2*m
    u = [transpose(a)[k]+b[k] for k in range(inner)]
    tape = Tape()
    top = [[tape.node(Jet(F(0), value)) for value in row] for row in u]
    bottom = [[tape.node(Jet(delta*int(i == j))) for j in range(r)]
              for i in range(r)]
    x = top+bottom
    small = eye_plus(matmul(transpose(x), x))
    det = determinant(small)
    gradient = tape.backward(det)
    alpha = 1+delta**2
    normalization = -2*delta*alpha**(r-2)
    recovered = [[gradient[bottom[i][m+j].index].c2/normalization
                  for j in range(m)] for i in range(m)]
    expected = matmul(a, b)
    assert recovered == expected
    g = matmul(transpose(u), u)
    tr_g = sum(g[i][i] for i in range(r))
    latent_inverse = inverse([[entry.value for entry in row] for row in small])
    score_bottom = matmul([[entry.value for entry in row] for row in bottom],
                          latent_inverse)
    d0, d1, d2 = det.value.c0, det.value.c1, det.value.c2
    # r=2*m, so the base of D^(-1/2) is rational even for rational delta.
    z0 = alpha**(-m)
    zjet = Jet(z0, -z0*d1/(2*d0),
               -z0*d2/(2*d0)+3*z0*d1*d1/(8*d0*d0))
    for i in range(r):
        for j in range(r):
            observed = gradient[bottom[i][j].index]
            expected_jet = Jet(
                2*delta*alpha**(r-1)*int(i == j),
                F(0),
                2*delta*alpha**(r-2)*(tr_g*int(i == j)-g[i][j]))
            assert observed == expected_jet
            assert latent_inverse[i][j] == Jet(F(int(i == j), 1)/alpha,
                                                F(0), -g[i][j]/alpha**2)
            assert score_bottom[i][j] == Jet(delta*int(i == j)/alpha,
                                             F(0), -delta*g[i][j]/alpha**2)
            # Derivatives of log(D) and Z=D^(-1/2) require no transcendental
            # constants in these jet checks. They follow the terminal chain rule.
            observed_log_gradient = observed/det.value
            assert observed_log_gradient == Jet(2*delta*int(i == j)/alpha,
                                                 F(0), -2*delta*g[i][j]/alpha**2)
            observed_z_gradient = -zjet*observed/(2*det.value)
            expected_z_gradient = Jet(
                -delta*z0*int(i == j)/alpha, F(0),
                delta*z0*(g[i][j]+tr_g*int(i == j)/2)/alpha**2)
            assert observed_z_gradient == expected_z_gradient
    return {'left_rows': m, 'inner': inner, 'rank_width': r,
            'reference_forward_gates': tape.arithmetic_gates,
            'recovered_entries': m*m}


def verify_inverse_recovery(a, b, delta):
    m, r = len(a), len(b)
    assert len(a[0]) == r and len(b[0]) == m
    u = a+transpose(b)
    x = [[Jet(F(0), value) for value in row] for row in u]
    x += [[Jet(delta*int(i == j)) for j in range(r)] for i in range(r)]
    q = eye_plus(matmul(x, transpose(x)))
    qinv = inverse(q)
    alpha = 1+delta**2
    recovered = [[-alpha*qinv[i][m+j].c2 for j in range(m)]
                 for i in range(m)]
    assert recovered == matmul(a, b)
    return m*m


def omega(x, y, z):
    x, y, z = sorted((F(x), F(y), F(z)), reverse=True)
    if not z:
        return x+y
    return x+y+max(F(0), (x+y)*z-x*y)**2/(4*x*y*z)


def run():
    rng = random.Random(20261201)
    scalar_cases = []
    inverse_cases = 0
    sylvester_cases = 0
    for m in (1, 2, 3):
        for inner in (1, 2, 4, 7):
            for delta in (F(1, 3), F(1, 1000)):
                a = random_matrix(rng, m, inner)
                b = random_matrix(rng, inner, m)
                scalar_cases.append(verify_scalar_recovery(a, b, delta))
    for m in (1, 2, 3, 4):
        for r in (1, 2, 3, 4):
            for delta in (F(1, 3), F(1, 1000)):
                a = random_matrix(rng, m, r)
                b = random_matrix(rng, r, m)
                verify_inverse_recovery(a, b, delta)
                inverse_cases += 1
    for n in range(1, 7):
        for r in range(1, n+1):
            x = random_matrix(rng, n, r)
            lhs = determinant(eye_plus(matmul(x, transpose(x))))
            rhs = determinant(eye_plus(matmul(transpose(x), x)))
            assert lhs == rhs
            q_inverse = inverse(eye_plus(matmul(x, transpose(x))))
            h = inverse(eye_plus(matmul(transpose(x), x)))
            correction = matmul(matmul(x, h), transpose(x))
            woodbury = [[int(i == j)-correction[i][j] for j in range(n)]
                        for i in range(n)]
            assert q_inverse == woodbury
            sylvester_cases += 1
    samples = []
    for numerator in range(101):
        rho = F(numerator, 100)
        phi = 1+rho+rho*rho/4
        psi = F(2) if rho <= F(1, 2) else 1+rho+1/(4*rho)
        assert omega(1, rho, rho) == phi
        assert omega(1, 1, rho) == psi
        assert psi >= phi >= 1+rho
        assert phi >= F(9, 4)*rho
        if numerator in (0, 25, 50, 75, 100):
            samples.append({'rho': str(rho), 'scalar_exponent': str(phi),
                            'inverse_exponent': str(psi)})
    return {
        'status': 'PASS',
        'arithmetic': 'Exact fractions; reverse AD over Q[t]/(t^3)',
        'scalar_gradient_jet_reductions': len(scalar_cases),
        'inverse_jet_reductions': inverse_cases,
        'sylvester_identity_cases': sylvester_cases,
        'woodbury_identity_cases': sylvester_cases,
        'latent_inverse_and_score_jet_cases': len(scalar_cases),
        'logdet_and_actual_normalizer_gradient_jet_cases': len(scalar_cases),
        'rational_exponent_curve_checks': 101,
        'example_exponents': samples,
        'largest_reference_forward_gate_count': max(x['reference_forward_gates'] for x in scalar_cases),
        'scope': 'Finite checks validate the new algebraic identities. They do not validate the imported rectangular-exponent theorem or implement its fast algorithms.'
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    rendered = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
    print(rendered, end='')
