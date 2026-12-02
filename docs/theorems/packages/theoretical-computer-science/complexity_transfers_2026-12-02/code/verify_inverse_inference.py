#!/usr/bin/env python3
"""Exact finite checks for the inverse-assignment inference reduction.

Python standard library only.  This checks finite identities, not the
imported permanent lower bound or the analytic selection argument.
"""
from fractions import Fraction as F
from itertools import permutations
from math import factorial
from pathlib import Path
import json
import random
import time


def add(p, q):
    out = dict(p)
    for a, c in q.items():
        out[a] = out.get(a, F(0)) + c
        if not out[a]:
            del out[a]
    return out


def scale(p, c):
    return {a: c * b for a, b in p.items() if c * b}


def mul(p, q, degree):
    out = {}
    for a, c in p.items():
        for b, e in q.items():
            z = tuple(x + y for x, y in zip(a, b))
            if sum(z) <= degree:
                out[z] = out.get(z, F(0)) + c * e
    return {a: b for a, b in out.items() if b}


def compose(p, values, degree):
    dim = len(values)
    one = {(0,) * dim: F(1)}
    powers = [[one] for _ in values]
    for i, v in enumerate(values):
        for _ in range(degree):
            powers[i].append(mul(powers[i][-1], v, degree))
    out = {}
    for a, c in p.items():
        term = scale(one, c)
        for i, k in enumerate(a):
            if k:
                term = mul(term, powers[i][k], degree)
        out = add(out, term)
    return out


def homogeneous(p, degree):
    return {a: c for a, c in p.items() if sum(a) == degree}


def matrices(n):
    d = n - 1
    pairs = [(i, j) for i in range(d) for j in range(d)]
    C = [[F((n * (i == k) - 1) * (n * (j == l) - 1),
            n * n * (n - 1)) for k, l in pairs] for i, j in pairs]
    CI = [[F((n - 1) * (1 + (i == k)) * (1 + (j == l)))
           for k, l in pairs] for i, j in pairs]
    return pairs, C, CI


def covariance_checks(n):
    pairs, C, CI = matrices(n)
    dim = len(pairs)
    for i in range(dim):
        for j in range(dim):
            assert sum(C[i][k] * CI[k][j] for k in range(dim)) == (i == j)
    pair_counts = [[0] * dim for _ in range(dim)]
    for sigma in permutations(range(n)):
        active = [a for a, (i, j) in enumerate(pairs) if sigma[i] == j]
        for a in active:
            for b in active:
                pair_counts[a][b] += 1
    for a in range(dim):
        for b in range(dim):
            assert F(pair_counts[a][b], factorial(n)) - F(1, n*n) == C[a][b]
    return {"n": n, "dimension": dim, "permutations": factorial(n),
            "covariance_matches": True, "inverse_matches": True}


def inverse_taylor(n):
    """Compute exact degree-n Taylor polynomial of canonical inverse H."""
    degree = n
    pairs, C, CI = matrices(n)
    dim = len(pairs)
    zero = (0,) * dim
    one = {zero: F(1)}
    variables = []
    for i in range(dim):
        a = [0] * dim
        a[i] = 1
        variables.append({tuple(a): F(1)})
    Z = {}
    numerators = [{} for _ in pairs]
    for sigma in permutations(range(n)):
        active = [a for a, (i, j) in enumerate(pairs) if sigma[i] == j]
        linear = {}
        for a in active:
            linear = add(linear, variables[a])
        term = one
        exponential = one
        for k in range(1, degree + 1):
            term = mul(term, linear, degree)
            exponential = add(exponential, scale(term, F(1, factorial(k))))
        Z = add(Z, exponential)
        for a in active:
            numerators[a] = add(numerators[a], exponential)
    z0 = Z[zero]
    normalized_tail = scale(add(Z, {zero: -z0}), -1 / z0)
    inverse_Z = {}
    term = one
    for k in range(degree + 1):
        inverse_Z = add(inverse_Z, scale(term, 1 / z0))
        term = mul(term, normalized_tail, degree)
    forward = [add(mul(p, inverse_Z, degree), {zero: -F(1, n)})
               for p in numerators]
    inverse = []
    for a in range(dim):
        p = {}
        for b in range(dim):
            p = add(p, scale(variables[b], CI[a][b]))
        inverse.append(p)
    for k in range(2, degree + 1):
        residual = [homogeneous(compose(p, inverse, degree), k) for p in forward]
        for a in range(dim):
            correction = {}
            for b in range(dim):
                correction = add(correction, scale(residual[b], -CI[a][b]))
            inverse[a] = add(inverse[a], correction)
    assert [compose(p, inverse, degree) for p in forward] == variables
    assert [compose(p, forward, degree) for p in inverse] == variables
    return pairs, C, inverse


def series_mul(a, b, degree):
    out = [F(0)] * (degree + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= degree:
                out[i+j] += x*y
    return out


def evaluate_series(p, values, degree):
    one = [F(1)] + [F(0)] * degree
    powers = [[one] for _ in values]
    for i, v in enumerate(values):
        for _ in range(degree):
            powers[i].append(series_mul(powers[i][-1], v, degree))
    out = [F(0)] * (degree + 1)
    for a, c in p.items():
        term = [c] + [F(0)] * degree
        for i, k in enumerate(a):
            if k:
                term = series_mul(term, powers[i][k], degree)
        out = [x + y for x, y in zip(out, term)]
    return out


def verify_reconstruction(X, data):
    n = len(X)
    degree = n
    pairs, C, inverse = data
    dim = len(pairs)
    theta = []
    for i, j in pairs:
        theta.append([F(0)] + [F((-1)**(k+1), k) *
                     (X[i][j]**k + X[-1][-1]**k - X[i][-1]**k - X[-1][j]**k)
                     for k in range(1, degree+1)])
    h = [[F(0)] * (degree + 1) for _ in range(dim)]
    for k in range(1, degree + 1):
        residual = [theta[a][k] - evaluate_series(inverse[a], h, degree)[k]
                    for a in range(dim)]
        for a in range(dim):
            h[a][k] = sum(C[a][b] * residual[b] for b in range(dim))
    assert [evaluate_series(p, h, degree) for p in inverse] == theta
    M = [[[F(0)] * (degree+1) for _ in range(n)] for _ in range(n)]
    for a, (i, j) in enumerate(pairs):
        M[i][j] = list(h[a])
        M[i][j][0] += F(1, n)
    for i in range(n-1):
        M[i][-1] = [F(k == 0) - sum(M[i][j][k] for j in range(n-1))
                    for k in range(degree+1)]
    for j in range(n-1):
        M[-1][j] = [F(k == 0) - sum(M[i][j][k] for i in range(n-1))
                    for k in range(degree+1)]
    M[-1][-1] = [sum(M[i][j][k] for i in range(n-1) for j in range(n-1))
                 - F((n-2) * (k == 0)) for k in range(degree+1)]
    R = [F(0)] * n
    for i in range(n):
        for j in range(n):
            geometric_derivative = [F(X[i][j] * (-X[i][j])**k) for k in range(n)]
            term = series_mul(geometric_derivative, M[i][j], n-1)
            R = [x+y for x, y in zip(R, term)]
    P = [F(factorial(n))]
    for k in range(1, n+1):
        P.append(sum(R[l] * P[k-1-l] for l in range(k)) / k)
    direct = [F(0)] * (n+1)
    for sigma in permutations(range(n)):
        term = [F(1)] + [F(0)] * n
        for i in range(n):
            term = series_mul(term, [F(1), F(X[i][sigma[i]])], n)
        direct = [x+y for x,y in zip(direct, term)]
    assert P == direct
    permanent = sum(__import__('functools').reduce(lambda a,b:a*b,
                    (X[i][sigma[i]] for i in range(n)), 1)
                    for sigma in permutations(range(n)))
    assert P[-1] == permanent
    return {"n": n, "X": X, "permanent": permanent,
            "coefficients": [str(x) for x in P], "all_coefficients_match": True}


def main():
    start = time.time()
    covariance = [covariance_checks(n) for n in range(2, 7)]
    rng = random.Random(20261202)
    cases = []
    inverse_sizes = []
    for n in (2, 3):
        data = inverse_taylor(n)
        inverse_sizes.append({"n": n, "degree": n,
                              "terms_per_coordinate": [len(p) for p in data[2]],
                              "both_compositions_are_identity": True})
        for _ in range(20):
            X = [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
            cases.append(verify_reconstruction(X, data))
    out = {"status": "PASS", "exact_arithmetic": "fractions.Fraction",
           "covariance": covariance, "inverse_taylor": inverse_sizes,
           "reconstruction_cases": cases, "elapsed_seconds": time.time()-start,
           "scope": "Finite covariance, two-way formal inversion, gauge, marginal completion, and permanent coefficient identities. Not a verification of the imported lower bound or analytic lemmas."}
    path = Path(__file__).resolve().parent.parent / "verification" / "inverse_inference_checks.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "covariance_orders": list(range(2,7)),
                      "formal_inverse_orders": [2,3], "reconstruction_cases": len(cases),
                      "report": str(path), "elapsed_seconds": out["elapsed_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
