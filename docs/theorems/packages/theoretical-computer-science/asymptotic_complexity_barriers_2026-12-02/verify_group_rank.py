#!/usr/bin/env python3
"""Exact finite checks for group_rank.tex; Python 3 standard library only.

These checks do not verify the accepted asymptotic matrix-multiplication input.
They check its finite algebraic reductions and all graph examples through 5 vertices.
Run: python3 verify_group_rank.py --output group_checks.json
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from random import Random

P = 3
HALF = 2  # inverse of 2 modulo 3


def matrix_rank(a):
    if not a:
        return 0
    a = [[x % P for x in row] for row in a]
    nr, nc, r = len(a), len(a[0]), 0
    for c in range(nc):
        pivot = next((i for i in range(r, nr) if a[i][c]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = 1 if a[r][c] == 1 else 2
        a[r] = [(inv * x) % P for x in a[r]]
        for i in range(nr):
            if i != r and a[i][c]:
                scale = a[i][c]
                a[i] = [(x - scale * y) % P for x, y in zip(a[i], a[r])]
        r += 1
        if r == nr:
            break
    return r


def message_word(lam, a, m=None):
    if m is None:
        m = len(a[0]) if a else 0
    return tuple(sum(lam[r] * a[r][j] for r in range(len(a))) % P for j in range(m))


def weight_distribution(a, m=None):
    if m is None:
        m = len(a[0]) if a else 0
    counts = [0] * (m + 1)
    for lam in product(range(P), repeat=len(a)):
        w = sum(x != 0 for x in message_word(lam, a, m))
        counts[w] += 1
    return counts


def repeat_columns(a, copies):
    return [[x for x in row for _ in range(copies)] for row in a]


def rank_value(a):
    """Integer expression predicted for asymptotic rank by the conditional theorem."""
    k, m = len(a), len(a[0])
    return pow(P, 8 * m) * sum(
        pow(P, sum(x != 0 for x in message_word(lam, a)))
        for lam in product(range(P), repeat=k)
    )


def pencil_matrix(a, lam):
    m = len(a[0])
    d = 8 * m
    mat = [[0] * d for _ in range(d)]
    word = message_word(lam, a)
    for i in range(m):
        for j in range(4):
            x = 8 * i + 2 * j
            mat[x][x + 1] = word[i]
            mat[x + 1][x] = -word[i] % P
    return mat


def bilinear(a, v, w):
    k, m = len(a), len(a[0])
    totals = [0] * k
    for i in range(m):
        coeff = sum(v[8 * i + 2 * j] * w[8 * i + 2 * j + 1]
                    - v[8 * i + 2 * j + 1] * w[8 * i + 2 * j]
                    for j in range(4)) % P
        for r in range(k):
            totals[r] = (totals[r] + a[r][i] * coeff) % P
    return tuple(totals)


def group_mul(a, g, h):
    v, z = g
    w, u = h
    b = bilinear(a, v, w)
    return (tuple((x + y) % P for x, y in zip(v, w)),
            tuple((x + y + HALF * t) % P for x, y, t in zip(z, u, b)))


def group_inv(g):
    return tuple(tuple(-x % P for x in part) for part in g)


def reduced_incidence(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    unseen = set(range(n))
    roots = []
    while unseen:
        root = min(unseen)
        roots.append(root)
        stack = [root]
        unseen.remove(root)
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
    rows = [v for v in range(n) if v not in roots]
    a = [[((1 if vertex == u else 0) - (1 if vertex == v else 0)) % P
          for u, v in edges] for vertex in rows]
    return a, len(roots)


def count_three_colorings(n, edges):
    return sum(all(labels[u] != labels[v] for u, v in edges)
               for labels in product(range(P), repeat=n))


def verify():
    rng = Random(20261202)
    counts = Counter()

    # Exact Weyl-matrix check: basis permutation and phases in F_3.
    for x, y, xp, yp, j in product(range(P), repeat=5):
        # U_xy e_j = zeta^(x*j+x*y/2) e_(j+y).
        left_index = (j + yp + y) % P
        left_phase = (xp * j + HALF * xp * yp + x * (j + yp) + HALF * x * y) % P
        right_index = (j + y + yp) % P
        right_phase = (HALF * (x * yp - y * xp)
                       + (x + xp) * j + HALF * (x + xp) * (y + yp)) % P
        assert (left_index, left_phase) == (right_index, right_phase)
        counts['weyl_basis_products'] += 1

    # Independent Gaussian ranks and integer degree-moment sums.
    for _ in range(80):
        k, m = rng.randint(1, 3), rng.randint(1, 4)
        a = [[rng.randrange(P) for _ in range(m)] for _ in range(k)]
        d = 8 * m
        dim_sum = 0
        moment = 0
        for lam in product(range(P), repeat=k):
            r = matrix_rank(pencil_matrix(a, lam))
            w = sum(x != 0 for x in message_word(lam, a))
            assert r == 8 * w
            multiplicity, degree = pow(P, d - r), pow(P, r // 2)
            dim_sum += multiplicity * degree * degree
            # degree^(9/4) is an integer here, since r is divisible by 8.
            moment += multiplicity * pow(P, 9 * r // 8)
            counts['independent_pencil_ranks'] += 1
        assert dim_sum == pow(P, d + k)
        assert moment == rank_value(a)
        counts['semisimple_dimension_and_moment_checks'] += 1

        zero = ((0,) * d, (0,) * k)
        for _ in range(5):
            def random_element():
                return (tuple(rng.randrange(P) for _ in range(d)),
                        tuple(rng.randrange(P) for _ in range(k)))
            g, h, t = random_element(), random_element(), random_element()
            assert group_mul(a, group_mul(a, g, h), t) == group_mul(a, g, group_mul(a, h, t))
            assert group_mul(a, g, zero) == g == group_mul(a, zero, g)
            assert group_mul(a, g, group_inv(g)) == zero
            assert group_mul(a, group_mul(a, g, g), g) == zero
            comm = group_mul(a, group_mul(a, group_mul(a, g, h), group_inv(g)), group_inv(h))
            assert comm == ((0,) * d, bilinear(a, g[0], h[0]))
            counts['group_law_trials'] += 1

    examples = []
    # Exhaustive graph family, with coloring enumeration independent of code enumeration.
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            m = len(edges)
            a, c = reduced_incidence(n, edges)
            k = len(a)
            wdist = weight_distribution(a, m)
            coloring_count = count_three_colorings(n, edges)
            assert coloring_count == pow(P, c) * wdist[m]
            assert matrix_rank(a) == k
            assert sum(wdist) == pow(P, k)
            counts['graphs_coloring_coefficient'] += 1
            if m == 0:
                continue
            assert all(any(a[r][i] for r in range(k)) for i in range(m))
            s = k + 2
            expanded = repeat_columns(a, s)
            value = rank_value(expanded)
            d, dimension_log = 8 * s * m, 8 * s * m + k
            normalized = value // pow(P, d)
            assert value % pow(P, d) == 0
            base = pow(P, s)
            decoded = []
            remainder = normalized
            for _ in range(m + 1):
                remainder, digit = divmod(remainder, base)
                decoded.append(digit)
            assert remainder == 0
            assert decoded == wdist
            counts['single_query_digit_decodings'] += 1
            threshold = pow(P, 9 * s * m)
            if coloring_count:
                assert value >= threshold
            else:
                assert value * 9 <= threshold
            counts['exact_approximation_gaps'] += 1
            # Constant-error theorem: fixed 68-fold replication and the
            # rational exponent gap obtained from a 33/34 Max-3-Cut gap.
            assert k <= m
            const_d = 544 * m + k
            delta = Fraction(2 * m - k, const_d)
            assert delta >= Fraction(1, 545)
            assert Fraction(1, 2000) < Fraction(1, 1090)
            max_weight = max(i for i, count in enumerate(wdist) if count)
            if max_weight == m:
                # A full-weight term supplies the lower exponent threshold.
                assert wdist[m] >= 1
            elif 34 * max_weight <= 33 * m:
                exact_upper_gap = Fraction(68 * m - k - 68 * max_weight, const_d)
                assert exact_upper_gap >= Fraction(1, 545)
            else:
                # Such a graph need not lie in the classical gap promise.
                continue
            assert Fraction(1090, 2000) < 1
            assert Fraction(1090, 545) - Fraction(1090, 2000) > 1
            counts['constant_error_gap_rational_checks'] += 1
            if (n == 3 and m == 3) or (n == 4 and m == 6):
                examples.append({
                    'vertices': n, 'edges': edges, 'code_dimension': k,
                    'weight_distribution': wdist, 'three_colorings': coloring_count,
                    'column_repetition': s, 'log3_group_order': dimension_log,
                    'rank_value': str(value), 'threshold': str(threshold),
                    'exponent_threshold_fraction': [9 * s * m, dimension_log],
                    'exponent_gap_fraction': [2, dimension_log],
                })

    a = [[1, 0, 1], [0, 1, 0]]
    b = [[1, 0, 1], [0, 1, 1]]
    assert weight_distribution(a) == [1, 2, 2, 4]
    assert weight_distribution(b) == [1, 0, 6, 2]
    assert rank_value(a) == 133 * pow(P, 24)
    assert rank_value(b) == 109 * pow(P, 24)
    counts['equal_order_contrast'] += 1

    # Weighted-to-unweighted conversion, independent of the group identities.
    for _ in range(40):
        n = rng.randint(2, 5)
        possible = list(combinations(range(n), 2))
        edges = [e for e in possible if rng.randrange(2)]
        if not edges:
            edges = [possible[0]]
        raw = [rng.randint(1, 31) for _ in edges]
        weights = [Fraction(x, sum(raw)) for x in raw]
        t = len(edges)
        base = 68 * t
        copies = [(base * w.numerator + w.denominator - 1) // w.denominator for w in weights]
        total = sum(copies)
        assert base <= total <= base + t
        for labels in product(range(P), repeat=n):
            old_fraction = sum((w for w, (u, v) in zip(weights, edges)
                                if labels[u] != labels[v]), Fraction(0))
            new_cut = sum(c for c, (u, v) in zip(copies, edges) if labels[u] != labels[v])
            assert Fraction(new_cut, total) <= old_fraction + Fraction(1, 68)
            if old_fraction == 1:
                assert new_cut == total
            if old_fraction <= Fraction(65, 68):
                assert Fraction(new_cut, total) <= Fraction(33, 34)
            counts['weighted_rounding_coloring_checks'] += 1
        counts['weighted_rounding_instances'] += 1

    return {
        'status': 'PASS',
        'seed': 20261202,
        'arithmetic': 'Exact integers and arithmetic modulo 3; no floating-point tests.',
        'scope': 'Finite checks of reductions, not verification of the accepted asymptotic rank premise.',
        'checks': dict(counts),
        'examples': examples,
        'equal_order_example': {
            'log3_group_order': 26, 'rank_factors_after_dividing_by_3pow24': [133, 109],
            'largest_irreducible_degree': '3^12', 'center_order': 9,
        },
        'constant_approximation_parameters': {
            'source_gap_epsilon': '1/68', 'weighted_no_case': '65/68',
            'unweighted_no_case': '33/34', 'rounding_base_multiplier': 68,
            'column_repetition': 68, 'exponent_separation': '1/545',
            'midpoint_offset': '1/1090', 'approximation_error': '1/2000',
            'rank_factor': '|Gamma|^(1/2000)', 'rational_comparison_power': 1090,
        },
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', default='group_checks.json')
    args = parser.parse_args()
    result = verify()
    with open(args.output, 'w', encoding='utf-8') as f:
        json.dump(result, f, indent=2)
        f.write('\n')
    print(json.dumps({'status': result['status'], 'checks': result['checks'], 'output': args.output}, indent=2))
