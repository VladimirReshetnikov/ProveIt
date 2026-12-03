#!/usr/bin/env python3
"""Exact small-instance checks for nilpotent probes and rational-series learning.

This uses the EXPONENTIAL truncated-word shift, not the imported polynomial-size
hitting tuple.  It independently checks the algebraic query identities, pivot
reconstruction, characteristic-two behavior, and membership lower-bound family.
Only Python's standard library is required.
"""
from __future__ import annotations
import argparse
import itertools
import json
from pathlib import Path


def words(n, bound):
    return [w for k in range(bound) for w in itertools.product(range(n), repeat=k)]


def eye(d):
    return {(i, i): 1 for i in range(d)}


def add_scaled(dst, src, c, p):
    c %= p
    if not c:
        return
    for key, value in src.items():
        v = (dst.get(key, 0) + c * value) % p
        if v:
            dst[key] = v
        else:
            dst.pop(key, None)


def smul(a, b, p):
    rows = {}
    for (k, j), val in b.items():
        rows.setdefault(k, []).append((j, val))
    out = {}
    for (i, k), val in a.items():
        for j, val2 in rows.get(k, []):
            out[i, j] = (out.get((i, j), 0) + val * val2) % p
    return {k: v for k, v in out.items() if v}


def kron(a, b, db, p):
    return {(i * db + k, j * db + l): av * bv % p
            for (i, j), av in a.items() for (k, l), bv in b.items()
            if av * bv % p}


def rowmul(row, mat, p):
    return [sum(row[i] * mat[i][j] for i in range(len(row))) % p
            for j in range(len(mat[0]))]


def mm(a, b, p):
    if not a:
        return []
    return [[sum(x * y for x, y in zip(row, col)) % p
             for col in zip(*b)] for row in a]


def coefficient(model, word, p):
    alpha, matrices, beta = model
    row = list(alpha)
    for letter in word:
        row = rowmul(row, matrices[letter], p)
    return sum(a * b for a, b in zip(row, beta)) % p


def oracle(model, matrices, dimension, nil_index, p):
    """Tiny exact oracle, by finite word expansion; not an efficient evaluator."""
    alpha, transitions, beta = model
    answer = {}
    frontier = [(tuple(alpha), eye(dimension))]
    for length in range(nil_index):
        nxt = []
        for row, product in frontier:
            value = sum(a * b for a, b in zip(row, beta)) % p
            add_scaled(answer, product, value, p)
            for a, x in enumerate(matrices):
                pr = smul(product, x, p)
                if pr:
                    nxt.append((tuple(rowmul(row, transitions[a], p)), pr))
        frontier = nxt
    assert not frontier, "Query was not nilpotent to the promised degree"
    return answer


def word_shifts(n, r):
    ws = words(n, r)
    index = {w: j for j, w in enumerate(ws)}
    hs = [{(index[w], index[w + (a,)]): 1 for w in ws if len(w) + 1 < r}
          for a in range(n)]
    return ws, hs


def word_products(ws, hs, d, p):
    out = {(): eye(d)}
    for w in ws[1:]:
        out[w] = smul(out[w[:-1]], hs[w[-1]], p)
    return out


def block_queries(hs, d, p, bridge):
    """bridge=None is the concatenation probe; integer a is the letter probe."""
    big = d * d
    out = []
    for a, h in enumerate(hs):
        left, right = kron(h, eye(d), d, p), kron(eye(d), h, d, p)
        b = dict(left)
        b.update({(i + big, j + big): v for (i, j), v in right.items()})
        cross = left if bridge is None else (eye(big) if a == bridge else {})
        b.update({(i, j + big): v for (i, j), v in cross.items()})
        assert all(i < j for i, j in b), "All probes must be strictly upper triangular"
        out.append(b)
    return out


def top_right(value, d):
    big = d * d
    return {(i, j - big): x for (i, j), x in value.items() if i < big <= j}


def reshuffle(value, d):
    big = d * d
    out = [[0] * big for _ in range(big)]
    for (i, j), x in value.items():
        a, c = divmod(i, d)
        b, e = divmod(j, d)
        out[a * d + b][c * d + e] = x
    return out


def flat(value, d):
    out = [0] * (d * d)
    for (i, j), v in value.items():
        out[i * d + j] = v
    return out


def pivot_columns(a, p):
    a = [row[:] for row in a]
    if not a:
        return []
    row, pivots = 0, []
    for col in range(len(a[0])):
        q = next((j for j in range(row, len(a)) if a[j][col] % p), None)
        if q is None:
            continue
        a[row], a[q] = a[q], a[row]
        inv = pow(a[row][col] % p, -1, p)
        a[row] = [v * inv % p for v in a[row]]
        for j in range(row + 1, len(a)):
            if a[j][col]:
                c = a[j][col]
                a[j] = [(x - c * y) % p for x, y in zip(a[j], a[row])]
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return pivots


def inverse(a, p):
    n = len(a)
    z = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for k in range(n):
        q = next(i for i in range(k, n) if z[i][k] % p)
        z[k], z[q] = z[q], z[k]
        c = pow(z[k][k] % p, -1, p)
        z[k] = [v * c % p for v in z[k]]
        for i in range(n):
            if i != k:
                c = z[i][k]
                z[i] = [(x - c * y) % p for x, y in zip(z[i], z[k])]
    return [row[n:] for row in z]


def reconstruct(k, kas, g, p):
    columns = pivot_columns(k, p)
    rank = len(columns)
    if not rank:
        return ([0], [[[0]] for _ in kas], [0]), 0
    u = [[row[j] for j in columns] for row in k]
    rows = pivot_columns([list(x) for x in zip(*u)], p)
    minor = [[k[i][j] for j in columns] for i in rows]
    inv = inverse(minor, p)
    trans = [mm(inv, [[ka[i][j] for j in columns] for i in rows], p) for ka in kas]
    alpha = [g[j] for j in columns]
    beta = [row[0] for row in mm(inv, [[g[i]] for i in rows], p)]
    return (alpha, trans, beta), rank


def true_hankel_rank(model, n, r, p):
    ws = words(n, r)
    h = [[coefficient(model, u + v, p) for v in ws] for u in ws]
    return len(pivot_columns(h, p))


def run_case(name, model, r, p):
    n = len(model[1])
    ws, hs = word_shifts(n, r)
    d = len(ws)
    products = word_products(ws, hs, d, p)
    f_h = oracle(model, hs, d, r, p)
    g = flat(f_h, d)
    concat = oracle(model, block_queries(hs, d, p, None), 2*d*d, 2*r, p)
    m0 = top_right(concat, d)
    add_scaled(m0, kron(eye(d), f_h, d, p), 1, p)
    k = reshuffle(m0, d)
    kas = []
    for a in range(n):
        value = oracle(model, block_queries(hs, d, p, a), 2*d*d, 2*r, p)
        kas.append(reshuffle(top_right(value, d), d))
    # Compare all probe outputs with their exponentially written mathematical sums.
    for bridge, compressed in [(None, k)] + list(enumerate(kas)):
        direct = [[0] * (d*d) for _ in range(d*d)]
        for u in ws:
            pu = [(i*d+j, x) for (i, j), x in products[u].items()]
            for v in ws:
                middle = () if bridge is None else (bridge,)
                c = coefficient(model, u + middle + v, p)
                if not c:
                    continue
                pv = [(i*d+j, x) for (i, j), x in products[v].items()]
                for i, x in pu:
                    for j, y in pv:
                        direct[i][j] = (direct[i][j] + c*x*y) % p
        assert compressed == direct, (name, p, bridge, 'probe identity')
    learned, rank = reconstruct(k, kas, g, p)
    actual_rank = true_hankel_rank(model, n, r, p)
    assert rank == actual_rank
    tests = words(n, 2*r + 4)
    for w in tests:
        assert coefficient(learned, w, p) == coefficient(model, w, p), (name, p, w)
    return {'case': name, 'field': f'F_{p}', 'alphabet_size': n,
            'rank_bound': r, 'supplied_hidden_states': len(model[0]),
            'true_hankel_rank': actual_rank, 'learned_states': rank,
            'base_probe_dimension': d, 'largest_query_dimension': 2*d*d,
            'nonadaptive_query_count': n+2, 'all_probe_entries_match': True,
            'coefficient_words_checked': len(tests),
            'maximum_word_length_checked': 2*r+3,
            'all_coefficients_match': True}


def point_word_model(word, n):
    r = len(word) + 1
    mats = [[[0] * r for _ in range(r)] for _ in range(n)]
    for j, a in enumerate(word):
        mats[a][j][j+1] = 1
    return ([1] + [0]*(r-1), mats, [0]*(r-1) + [1])


def lower_bound_check(n, r, p):
    hidden = list(itertools.product(range(n), repeat=r-1))
    for w in hidden:
        model = point_word_model(w, n)
        assert true_hankel_rank(model, n, r, p) == r
        for v in words(n, r+1):
            assert coefficient(model, v, p) == int(v == w)
    # Every query outside this finite hidden list is uninformative; each query in
    # it can eliminate only one hidden target along the all-zero transcript.
    asked = hidden[:-2]
    survivors = [w for w in hidden if all(w != q for q in asked)]
    assert len(survivors) == 2
    return {'alphabet_size': n, 'exact_rank': r, 'field': f'F_{p}',
            'number_of_hidden_models': len(hidden),
            'all_models_have_exact_rank': r,
            'queries_on_zero_transcript': len(asked),
            'indistinguishable_remaining_models': len(survivors),
            'deterministic_worst_case_lower_bound': len(hidden)-1,
            'monte_carlo_success_2_over_3_lower_bound':
                f'Q >= (2/3)*{len(hidden)} - 1'}


def horizon_check(r, p):
    """Sharp horizon pair z^(r-1) and z^(r-1)/(1-z^r), also in F_2."""
    f0 = point_word_model((0,)*(r-1), 1)
    alpha, matrices, beta = f0
    cycle = [row[:] for row in matrices[0]]
    cycle[r-1][0] = 1
    f1 = (alpha[:], [cycle], beta[:])
    for model in (f0, f1):
        assert true_hankel_rank(model, 1, r, p) == r
    for k in range(2*r-1):
        assert coefficient(f0, (0,)*k, p) == coefficient(f1, (0,)*k, p)
    assert coefficient(f0, (0,)*(2*r-1), p) != coefficient(f1, (0,)*(2*r-1), p)
    for h in (2*r-1, 2*r):
        shift = {(i, i+1): 1 for i in range(h-1)}
        v0, v1 = (oracle(model, [shift], h, h, p) for model in (f0, f1))
        if h == 2*r-1:
            assert v0 == v1
        else:
            difference = dict(v0)
            add_scaled(difference, v1, -1, p)
            assert difference == {(0, 2*r-1): (-1) % p}
    return {'rank': r, 'field': f'F_{p}', 'both_minimal_ranks': r,
            'agreement_through_degree': 2*r-2,
            'first_distinguishing_degree': 2*r-1,
            'nilpotence_index_2r_minus_1_indistinguishable': True,
            'nilpotence_index_2r_distinguishes': True}


def dfa_model(transitions, accepting, initial=0):
    r, n = len(transitions), len(transitions[0])
    matrices = [[[0]*r for _ in range(r)] for _ in range(n)]
    for state, targets in enumerate(transitions):
        for a, target in enumerate(targets):
            matrices[a][state][target] = 1
    alpha = [int(state == initial) for state in range(r)]
    return alpha, matrices, accepting[:]


def minimal_dfa_state_count(transitions, accepting, initial=0):
    reachable, queue = {initial}, [initial]
    for state in queue:
        for target in transitions[state]:
            if target not in reachable:
                reachable.add(target)
                queue.append(target)
    classes = {state: accepting[state] for state in reachable}
    while True:
        ids, nxt = {}, {}
        for state in sorted(reachable):
            signature = (accepting[state], tuple(classes[t] for t in transitions[state]))
            nxt[state] = ids.setdefault(signature, len(ids))
        if all((classes[u] == classes[v]) == (nxt[u] == nxt[v])
               for u in reachable for v in reachable):
            return len(ids)
        classes = nxt


def dfa_check(name, transitions, accepting):
    r, n, p = len(transitions), len(transitions[0]), 2
    model = dfa_model(transitions, accepting)
    ws, hs = word_shifts(n, r)
    d = len(ws)
    f_h = oracle(model, hs, d, r, p)
    g = flat(f_h, d)
    m0 = top_right(oracle(model, block_queries(hs, d, p, None), 2*d*d, 2*r, p), d)
    add_scaled(m0, kron(eye(d), f_h, d, p), 1, p)
    k = reshuffle(m0, d)
    kas = [reshuffle(top_right(oracle(model, block_queries(hs, d, p, a),
                                    2*d*d, 2*r, p), d), d) for a in range(n)]
    learned, rank = reconstruct(k, kas, g, p)
    alpha, matrices, beta = learned
    states = [tuple(alpha)]
    index = {states[0]: 0}
    targets, final = [], []
    for row in states:
        dest = []
        for a in range(n):
            nxt = tuple(rowmul(row, matrices[a], p))
            if nxt not in index:
                index[nxt] = len(states)
                states.append(nxt)
            dest.append(index[nxt])
        targets.append(dest)
        final.append(sum(x*y for x, y in zip(row, beta)) % p)
        assert len(states) <= r, 'Recovered DFA exceeded promised hidden state count'
    count = minimal_dfa_state_count(transitions, accepting)
    assert len(states) == count
    test_words = words(n, 2*r+4)
    for w in test_words:
        state = 0
        for a in w:
            state = targets[state][a]
        assert final[state] == coefficient(model, w, p)
    return {'case': name, 'field': 'F_2', 'hidden_dfa_states': r,
            'minimal_dfa_states_by_partition_refinement': count,
            'recovered_minimal_weighted_rank': rank,
            'reachable_rows_in_learned_realization': len(states),
            'recovered_dfa_states': len(states),
            'contains_zero_row_dead_state': tuple([0]*len(alpha)) in index,
            'accepted_word_checks': len(test_words),
            'all_languages_match': True,
            'probe_dimension_warning': 'Diagnostic exponential word-shift embedding only.'}


def main(output_path=None):
    cyclic = ([1, 0], [[[1, 1], [0, 1]], [[0, 1], [1, 1]]], [1, 1])
    zero_constant = ([1, 0], [[[0, 1], [1, 0]], [[1, 0], [0, 0]]], [0, 1])
    redundant = ([1, 0, 0],
                 [[[1, 1, 0], [0, 1, 0], [0, 0, 1]],
                  [[0, 1, 0], [1, 1, 0], [0, 0, 2]]], [1, 1, 1])
    zero = ([0, 0], [[[1, 1], [0, 1]], [[0, 1], [1, 0]]], [1, 1])
    rank_one = ([1], [[[1]], [[2]]], [1])
    cases = [('cyclic_minimal', cyclic, 2),
             ('cyclic_zero_constant_term', zero_constant, 2),
             ('redundant_unreachable_state', redundant, 3),
             ('zero_series', zero, 3),
             ('single_word_10', point_word_model((1, 0), 2), 3),
             ('rank_one_cyclic', rank_one, 1)]
    records = [run_case(name, model, r, p) for p in (2, 3, 5)
               for name, model, r in cases]
    lower = [lower_bound_check(2, 4, p) for p in (2, 3, 5)]
    horizon = [horizon_check(r, p) for p in (2, 3, 5) for r in range(1, 9)]
    dfa_cases = [
        dfa_check('singleton_binary_word_01', [[1,3], [3,2], [3,3], [3,3]], [0,0,1,0]),
        dfa_check('even_number_of_ones', [[0,1], [1,0]], [1,0]),
        dfa_check('redundant_unreachable_even_state', [[0,1], [1,0], [2,1]], [1,0,1]),
        dfa_check('constant_empty_language', [[0,0]], [0]),
    ]
    report = {
        'status': 'PASS',
        'scope': 'Exact finite-field algebra checks only; not a formal proof.',
        'embedding_warning': 'Uses the exponential truncated-word shift, not the imported polynomial-size hitting tuple. No upstream hitting theorem or polynomial size claim is tested.',
        'case_count': len(records), 'cases': records,
        'coefficient_comparisons': sum(x['coefficient_words_checked'] for x in records),
        'membership_lower_bound_family': lower,
        'sharp_nilpotence_horizon': horizon,
        'minimal_dfa_recovery': dfa_cases,
    }
    path = Path(output_path) if output_path else Path(__file__).with_name('compressed_hankel_verification.json')
    path.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({key: report[key] for key in
                      ('status', 'case_count', 'coefficient_comparisons', 'embedding_warning')}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output')
    main(parser.parse_args().output)
