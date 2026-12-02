#!/usr/bin/env python3
"""Finite checks for 'The minimum spectral prices of hypergraph shares'.

Python 3 standard library only. These checks test cut identities, exact
first-activation formulas, primal/dual certificates, and the stated convex
algorithm. They do not compute arbitrary tensor subrank or prove the imported
Vrana--Christandl / Strassen theorems. Run from this file's directory.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, factorial, isclose, log
from pathlib import Path
import json
import random


def cut_vectors(k, edges):
    """One representative per cut: side A contains vertex 0, A != V."""
    vectors = []
    for mask in range(1 << (k - 1)):
        side = {0} | {v for v in range(1, k) if mask & (1 << (v - 1))}
        if len(side) == k:
            continue
        vectors.append(tuple(int(bool(set(e) & side) and bool(set(e) - side))
                             for e in edges))
    return vectors


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def compositions(n, parts):
    if parts == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for tail in compositions(n - a, parts - 1):
                yield (a,) + tail


def partition_upper(k, edges, q, n):
    cuts = cut_vectors(k, edges)
    ans = 0
    nf = factorial(n)
    for counts in compositions(n, len(edges)):
        denominator = 1
        for a in counts:
            denominator *= factorial(a)
        multiplicity = nf // denominator
        ans += multiplicity * q ** min(dot(counts, c) for c in cuts)
    return ans


def connected_spanning_count(k, edges, t):
    cuts = cut_vectors(k, edges)
    total = 0
    for selected in combinations(range(len(edges)), t):
        if all(sum(c[e] for e in selected) > 0 for c in cuts):
            total += 1
    return total


def objective(alpha, a, logs):
    values = [log(aj) + dot(cj, alpha) for aj, cj in zip(a, logs)]
    shift = max(values)
    weights = [exp(v - shift) for v in values]
    z = sum(weights)
    probs = [v / z for v in weights]
    grad = [sum(p * c[e] for p, c in zip(probs, logs))
            for e in range(len(alpha))]
    return shift + log(z), grad, probs


def frank_wolfe(k, edges, a, dimensions, iterations=2000):
    cuts = cut_vectors(k, edges)
    logs = [[log(q) for q in ds] for ds in dimensions]
    alpha = list(map(float, cuts[0]))
    best_lower = float('-inf')
    best_upper = float('inf')
    records = []
    checkpoints = {1, 2, 10, 100, iterations}
    for t in range(iterations + 1):
        value, grad, _ = objective(alpha, a, logs)
        vertex = min(cuts, key=lambda c: dot(c, grad))
        gap = dot(grad, alpha) - dot(grad, vertex)
        best_lower = max(best_lower, value - gap)
        best_upper = min(best_upper, value)
        if t in checkpoints:
            records.append(dict(iteration=t, objective=value, gap=gap,
                                lower=best_lower, upper=best_upper))
        if t < iterations:
            gamma = 2.0 / (t + 2)
            alpha = [(1 - gamma) * x + gamma * y
                     for x, y in zip(alpha, vertex)]
    return value, best_lower, best_upper, records


def path_exact_by_bisection(a, dimensions):
    """Independent 1D convex derivative solver for two-edge path."""
    logs = [[log(q) for q in ds] for ds in dimensions]

    def derivative(x):
        _, g, _ = objective([x, 1 - x], a, logs)
        return g[0] - g[1]

    if derivative(0.0) >= 0:
        point = 0.0
    elif derivative(1.0) <= 0:
        point = 1.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = (lo + hi) / 2
            if derivative(mid) > 0:
                hi = mid
            else:
                lo = mid
        point = (lo + hi) / 2
    return objective([point, 1 - point], a, logs)[0]


def finite_field_coefficient_check(q, n, modulus):
    """Whole sparse triangle degeneration, including tensor powers.

    The leading fiber x+y+z=q-1 is diagonal at each party. Local exponents
    sum to (x+y+z-g)^2 plus nonnegative shifts. Grouping all source support
    terms by local polynomial degrees implements the coefficient-map sum in
    Lemma 2.1, then verifies its leading diagonal over the requested prime field.
    """
    g = q - 1
    fiber = [xyz for xyz in product(range(q), repeat=3) if sum(xyz) == g]
    projections = [lambda x,y,z:(x,z), lambda x,y,z:(x,y), lambda x,y,z:(y,z)]
    labels = [{proj(*xyz): idx for idx, xyz in enumerate(fiber)}
              for proj in projections]
    assert all(len(d) == len(fiber) for d in labels)
    # Each term is assigned to a party that sees all involved edge labels.
    weights = [lambda x,z:x*x+2*x*z-2*g*x+g*g,
               lambda x,y:y*y+2*x*y-2*g*y,
               lambda y,z:z*z+2*y*z-2*g*z]
    shifts = [max(0, -min(w(*pair) for pair in labels[i]))
              for i,w in enumerate(weights)]
    leading_degree = n * sum(shifts)
    coefficient_terms = {}
    source_labels = list(product(range(q), repeat=3))
    for word in product(source_labels, repeat=n):
        local_pairs = [[proj(*xyz) for xyz in word] for proj in projections]
        if any(any(pair not in labels[i] for pair in pairs)
               for i,pairs in enumerate(local_pairs)):
            continue
        output = tuple(tuple(labels[i][pair] for pair in pairs)
                       for i,pairs in enumerate(local_pairs))
        degrees = tuple(sum(weights[i](*pair)+shifts[i] for pair in pairs)
                        for i,pairs in enumerate(local_pairs))
        if sum(degrees) == leading_degree:
            coefficient_terms[output] = (coefficient_terms.get(output, 0)+1) % modulus
    target = {(word,word,word): 1 for word in product(range(len(fiber)), repeat=n)}
    coefficient_terms = {key:val for key,val in coefficient_terms.items() if val}
    assert coefficient_terms == target
    return dict(edge_dimension=q, copies=n, characteristic=modulus,
                fiber_size=len(fiber), output_diagonal=len(target),
                leading_degree=leading_degree)


def main():
    checks = 0
    activation = []
    symmetric = []
    for k in range(3, 7):
        for r in range(2, k):
            if k == 6 and r == 2:
                continue  # Keep exhaustive finite checks comfortably small.
            edges = list(combinations(range(k), r))
            m = len(edges)
            cuts = cut_vectors(k, edges)
            lam = min(map(sum, cuts))
            assert lam == comb(k - 1, r - 1)
            tau = (k - 2) // (r - 1) + 1
            counts = [connected_spanning_count(k, edges, t)
                      for t in range(1, tau + 1)]
            assert all(x == 0 for x in counts[:-1]) and counts[-1] > 0
            if r == 2:
                assert counts[-1] == k ** (k - 2)
            checks += 3
            for q in [2, 3, 4]:
                for n in range(1, tau + 1):
                    expected = m ** n
                    if n == tau:
                        expected += factorial(tau) * counts[-1] * (q - 1)
                    observed = partition_upper(k, edges, q, n)
                    assert observed == expected
                    checks += 1
                alpha = [r / k] * m
                primal = log(m) + (lam / m) * log(q)
                dual = log(sum(q ** x for x in alpha))
                assert abs(primal - dual) < 2e-14
                checks += 1
                symmetric.append(dict(k=k, r=r, q=q, modes=m,
                                      mincut=lam, log_capacity=primal,
                                      capacity=exp(primal)))
            activation.append(dict(k=k, r=r, modes=m, first_copy=tau,
                                   spanning_minimal_subfamilies=counts[-1]))

    # Independent cut enumeration for two asymmetric connected examples.
    special = [
        (4, [(0, 1), (1, 2), (2, 3), (1, 3)]),
        (5, [(0, 1, 2), (2, 3), (3, 4), (0, 4)]),
    ]
    for k, edges in special:
        tau = next(t for t in range(1, len(edges) + 1)
                   if connected_spanning_count(k, edges, t))
        nt = connected_spanning_count(k, edges, tau)
        for q in (2, 5):
            for n in range(1, tau + 1):
                expected = len(edges) ** n
                if n == tau:
                    expected += factorial(tau) * nt * (q - 1)
                assert partition_upper(k, edges, q, n) == expected
                checks += 1

    # Exact rational normal certificates for the spectral exposing argument.
    expose_cases = [
        (3, [(0, 1), (1, 2)], [Fraction(1, 3), Fraction(2, 3)], [1, 1], 3),
        (3, [(0, 1), (0, 2), (1, 2)],
         [Fraction(5, 6), Fraction(2, 3), Fraction(1, 2)], [1, 1, 1], 6),
        (4, list(combinations(range(4), 2)), [Fraction(1, 2)] * 6, [1] * 6, 2),
        (4, list(combinations(range(4), 3)), [Fraction(3, 4)] * 4, [1] * 4, 4),
    ]
    exposed = []
    for k, edges, alpha, w, D in expose_cases:
        cuts = cut_vectors(k, edges)
        support_value = dot(w, alpha)
        assert all(dot(w, cut) >= support_value for cut in cuts)
        q = 2 ** D
        a = [wi * 2 ** int(D * (1 - x)) for wi, x in zip(w, alpha)]
        for ai, wi, x in zip(a, w, alpha):
            assert ai * 2 ** int(D * x) == wi * q
        cap = q * sum(w)
        exposed.append(dict(k=k, edges=[list(e) for e in edges],
                            alpha=[str(x) for x in alpha], positive_normal=w,
                            q=q, multiplicities=a, exact_capacity=cap))
        checks += 1 + len(a)

    # General nonsymmetric mode libraries on a path: independent bisection
    # determines the exact (up to rounding) convex optimum.
    rng = random.Random(631729)
    algorithm = []
    worst_error = 0.0
    for trial in range(24):
        modes = rng.randint(2, 6)
        a = [rng.randint(1, 7) for _ in range(modes)]
        dimensions = [[rng.randint(1, 12), rng.randint(1, 12)]
                      for _ in range(modes)]
        exact = path_exact_by_bisection(a, dimensions)
        value, lower, upper, history = frank_wolfe(
            3, [(0, 1), (1, 2)], a, dimensions, iterations=2000)
        L = max(sum(map(log, row)) for row in dimensions)
        bound = 2 * L * L / 2002
        assert lower - 1e-11 <= exact <= upper + 1e-11
        assert -1e-11 <= value - exact <= bound + 1e-11
        worst_error = max(worst_error, value - exact)
        for record in history:
            assert record['lower'] - 1e-11 <= exact <= record['upper'] + 1e-11
        checks += 2 + len(history)
        algorithm.append(dict(trial=trial, multiplicities=a,
                              dimensions=dimensions, independent_value=exact,
                              lower=lower, upper=upper,
                              final_error=value-exact,
                              proved_error_bound=bound))

    coefficient_checks = []
    for q,n in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
        for modulus in (2,3,5,7):
            coefficient_checks.append(finite_field_coefficient_check(q,n,modulus))
            checks += 1

    # The manuscript's concrete K4 example and strict endpoint data.
    k4_edges = list(combinations(range(4), 2))
    assert [partition_upper(4, k4_edges, 4, n) for n in (1, 2, 3)] == [6, 36, 504]
    assert 6 * (4 ** 0.5) == 12
    checks += 2

    report = dict(
        status='passed', checks=checks,
        interpretation='Finite cut/type and numerical optimization checks; not a tensor-kernel formal proof.',
        activation=activation, symmetric_capacities=symmetric,
        exact_exposing_certificates=exposed,
        algorithm_trials=algorithm, worst_numerical_error=worst_error,
        finite_field_coefficient_checks=coefficient_checks,
        concrete_example=dict(k=4, r=2, q=4, Q1=6, Q2=36, Q3=504,
                              asymptotic_subrank=12,
                              catalytic_subrank=11,
                              catalytic_note='The theorem, not this finite computation, proves this value.'),
    )
    here = Path(__file__).resolve()
    out = (here.parent.parent / 'data' / 'verification.json'
           if here.parent.name == 'code' else here.with_name('verification.json'))
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(dict(status='passed', checks=checks,
                          exact_activation_families=len(activation)+len(special),
                          symmetric_instances=len(symmetric),
                          convex_algorithm_trials=len(algorithm),
                          finite_field_coefficient_instances=len(coefficient_checks),
                          worst_numerical_error=worst_error,
                          output=out.name), indent=2))


if __name__ == '__main__':
    main()
