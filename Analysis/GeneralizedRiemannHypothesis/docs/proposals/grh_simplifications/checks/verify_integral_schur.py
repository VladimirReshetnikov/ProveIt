#!/usr/bin/env python3
"""Exact finite-ring checks for the integral-Schur proposal (standard library).

For a free group, an assignment of invertible matrices to generators is a
representation. We enumerate every 2x2 intertwiner over Z/p^e for selected
source/target assignments. This checks finite examples, not the universal
paper theorem or an implementation in Lean.
"""
from itertools import product
from math import gcd
from random import Random
import json

I = (1, 0, 0, 1)
U = (1, 1, 0, 1)
L = (1, 0, 1, 1)


def add(A, B, M):
    return tuple((a + b) % M for a, b in zip(A, B))


def sub(A, B, M):
    return tuple((a - b) % M for a, b in zip(A, B))


def scale(a, A, M):
    return tuple((a * x) % M for x in A)


def mul(A, B, M):
    a, b, c, d = A
    e, f, g, h = B
    return ((a*e + b*g) % M, (a*f + b*h) % M,
            (c*e + d*g) % M, (c*f + d*h) % M)


def det(A):
    return A[0] * A[3] - A[1] * A[2]


def inv(A, M):
    u = pow(det(A), -1, M)
    return scale(u, (A[3], -A[1], -A[2], A[0]), M)


def vp_cap(a, p, e):
    a %= p**e
    if not a:
        return e
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def length_from_card(card, p):
    out = 0
    while card > 1 and card % p == 0:
        card //= p
        out += 1
    assert card == 1, 'an O-module must have p-power cardinality'
    return out


def row_matrix(A):
    return [list(A[:2]), list(A[2:])]


def all_intertwiners(rho, sigma, M):
    return [X for X in product(range(M), repeat=4)
            if all(mul(X, A, M) == mul(B, X, M)
                   for A, B in zip(rho, sigma))]


def verify_case(name, p, e, rho, sigma, expected_length=None, scalar_gap=None):
    M = p**e
    assert len(rho) == len(sigma)
    assert all(gcd(det(A), M) == 1 for A in rho + sigma)
    H = all_intertwiners(rho, sigma, M)
    h = length_from_card(len(H), p)
    if expected_length is not None:
        assert h == expected_length, (name, h, expected_length)
    gaps = [vp_cap(det(A) - det(B), p, e) for A, B in zip(rho, sigma)]
    assert h <= e and all(h <= v for v in gaps), (name, h, gaps)
    generator = None
    s = e
    if h:
        generator = min((X for X in H if any(X)),
                        key=lambda X: min(vp_cap(a, p, e) for a in X))
        s = min(vp_cap(a, p, e) for a in generator)
        normalized = tuple(a // p**s for a in generator)
        assert gcd(det(normalized), p) == 1, (name, generator, normalized)
        assert e - s == h, (name, s, h)
        assert {scale(a, generator, M) for a in range(M)} == set(H)
        # The normalized intertwiner is an isomorphism modulo p^h.
        assert all(mul(normalized, A, p**h) == mul(B, normalized, p**h)
                   for A, B in zip(rho, sigma))
    if scalar_gap is not None:
        assert all(scale(scalar_gap, X, M) == (0, 0, 0, 0) for X in H)
        assert h <= vp_cap(scalar_gap, p, e)
    return {
        'name': name, 'prime': p, 'exponent': e, 'modulus': M,
        'source_generators': [row_matrix(A) for A in rho],
        'target_generators': [row_matrix(A) for A in sigma],
        'intertwiner_cardinality': len(H), 'intertwiner_length': h,
        'determinant_gap_valuations_capped_at_e': gaps,
        'determinant_bound_sharp': h == min(gaps),
        'cyclic_generator': row_matrix(generator) if generator else None,
        'generator_content_valuation': s,
        'scalar_gap_valuation': vp_cap(scalar_gap, p, e) if scalar_gap is not None else None,
        'all_assertions_passed': True,
    }


def random_unit_matrix(rng, M):
    while True:
        A = tuple(rng.randrange(M) for _ in range(4))
        if gcd(det(A), M) == 1:
            return A


def main():
    records = []
    negative = []
    enumerated_matrices = 0
    for p, e in ((2, 2), (2, 3), (3, 2)):
        M = p**e
        rho = (U, L)
        # I,U-I,L-I,UL-U-L+I generate all four matrix units.
        assert sub(U, I, M) == (0, 1, 0, 0)
        assert sub(L, I, M) == (0, 0, 1, 0)
        E11 = add(sub(sub(mul(U, L, M), U, M), L, M), I, M)
        assert E11 == (1, 0, 0, 0)
        assert sub(I, E11, M) == (0, 0, 0, 1)
        cases = [('identical', rho, rho, e, None)]
        P = (1, 1, 1, 2)
        sigma = tuple(mul(mul(P, A, M), inv(P, M), M) for A in rho)
        cases.append(('conjugate', rho, sigma, e, None))
        for r in range(1, e):
            t = p**r
            sigma = (U, L, scale(1 + t, I, M))
            cases.append((f'scalar_gap_r{r}', rho + (I,), sigma, r, t))
            sigma = (((1+t) % M, 1, 0, 1), L)
            cases.append((f'nonscalar_determinant_gap_r{r}', rho, sigma, r, None))
        rng = Random(20261127 + M)
        for j in range(8):
            sigma = tuple(random_unit_matrix(rng, M) for _ in rho)
            cases.append((f'arbitrary_target_{j}', rho, sigma, None, None))
        for j in range(8):
            sigma = tuple(add(A, scale(p, tuple(rng.randrange(M) for _ in range(4)), M), M)
                          for A in rho)
            cases.append((f'congruent_target_{j}', rho, sigma, None, None))
        for name, source, target, expected, scalar_gap in cases:
            records.append(verify_case(name, p, e, source, target, expected, scalar_gap))
            enumerated_matrices += M**4
        # Without source irreducibility the rank-one conclusion fails sharply.
        H = all_intertwiners((I,), (I,), M)
        h = length_from_card(len(H), p)
        assert len(H) == M**4 and h == 4*e > e
        negative.append({
            'modulus': M, 'prime': p, 'exponent': e,
            'source': 'trivial rank-two representation',
            'target': 'trivial rank-two representation',
            'intertwiner_cardinality': len(H), 'intertwiner_length': h,
            'annihilator': p**e, 'annihilator_valuation': e,
            'rank_one_length_bound_fails_as_expected': True,
        })
        enumerated_matrices += M**4
    out = {
        'verification_scope': 'Exact finite examples; not a proof of the universal theorem and not a Lean kernel check.',
        'coefficient_rings': ['Z/4Z', 'Z/8Z', 'Z/9Z'],
        'source_full_matrix_span': 'Verified using I, U-I, L-I, and UL-U-L+I.',
        'positive_cases': len(records), 'negative_hypothesis_checks': len(negative),
        'matrices_enumerated': enumerated_matrices,
        'cases_with_positive_length': sum(r['intertwiner_length'] > 0 for r in records),
        'cases_with_intermediate_length': sum(0 < r['intertwiner_length'] < r['exponent'] for r in records),
        'cases_with_sharp_determinant_bound': sum(r['determinant_bound_sharp'] for r in records),
        'all_assertions_passed': True,
        'cases': records,
        'necessity_of_irreducibility': negative,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
