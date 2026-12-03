#!/usr/bin/env python3
"""Exact certificates for the common-recurrent-state game theorem.

This implements support-layer recognition and exact certificate verification.
It DOES NOT implement the imported polynomial-time contraction algorithm.
The explicit certificates are generated from an analytically solved example.
All arithmetic relevant to acceptance is rational (fractions.Fraction).

Run: python3 code/verify_game_certificates.py
Outputs: verification/games/game_certificates.json and verification/games/game_checks.json.
Optional: python3 code/verify_game_certificates.py --verify path/to/file.json
The file may contain one object {'game': ..., 'certificate': ...} or a list.
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction as F
from itertools import product
import json
from math import isqrt
from pathlib import Path
import random


def rational(x):
    if isinstance(x, float):
        raise ValueError('Binary floats are not accepted as exact data')
    return F(x)


def decode_game(data):
    r = [[[rational(z) for z in row] for row in mat]
         for mat in data['rewards']]
    p = [[[[rational(z) for z in row] for row in mat] for mat in state]
         for state in data['transitions']]
    n = len(r)
    if not n or len(p) != n:
        raise ValueError('Wrong number of states')
    for i in range(n):
        if not r[i] or not r[i][0] or len(p[i]) != len(r[i]):
            raise ValueError('Empty or inconsistent action set')
        nb = len(r[i][0])
        for a in range(len(r[i])):
            if len(r[i][a]) != nb or len(p[i][a]) != nb:
                raise ValueError('Inconsistent second action set')
            for b in range(nb):
                row = p[i][a][b]
                if len(row) != n or any(x < 0 for x in row) or sum(row) != 1:
                    raise ValueError('Not a stochastic transition row')
    return r, p


def action_pairs(r, i):
    return product(range(len(r[i])), range(len(r[i][0])))


def universal_layers(game, target):
    """Recognize whether every policy pair reaches target.

    Simultaneous additions within each layer ensure ranks have their intended
    meaning. Failure includes a closed avoiding set and explicit pure pairs.
    """
    r, p = decode_game(game)
    n = len(r)
    if target not in range(n):
        raise ValueError('Invalid target')
    ranks = [None] * n
    ranks[target] = 0
    level = 0
    while any(v is None for v in ranks):
        old = {i for i, rank in enumerate(ranks) if rank is not None}
        added = []
        for i in range(n):
            if ranks[i] is not None:
                continue
            if all(sum(p[i][a][b][j] for j in old) > 0
                   for a, b in action_pairs(r, i)):
                added.append(i)
        if not added:
            outside = sorted(set(range(n)) - old)
            witness = {}
            for i in outside:
                witness[str(i)] = next([a, b] for a, b in action_pairs(r, i)
                                      if sum(p[i][a][b][j] for j in old) == 0)
            return {'success': False, 'target': target,
                    'closed_avoiding_set': outside,
                    'pure_pairs_on_closed_set': witness}
        level += 1
        for i in added:
            ranks[i] = level
    if n == 1:
        return {'success': True, 'target': target, 'ranks': ranks,
                'depth': 0, 'lower_layer_probability': '1',
                'uniform_expected_hitting_bound': '0'}
    drop = min(sum(p[i][a][b][j] for j in range(n) if ranks[j] < ranks[i])
               for i in range(n) if i != target
               for a, b in action_pairs(r, i))
    assert drop > 0
    depth = max(ranks)
    bound = F(depth) / drop**depth
    return {'success': True, 'target': target, 'ranks': ranks,
            'depth': depth, 'lower_layer_probability': str(drop),
            'uniform_expected_hitting_bound': str(bound)}


def verify_certificate(game, cert):
    r, p = decode_game(game)
    n = len(r)
    h = list(map(rational, cert['bias']))
    lower, upper = rational(cert['lower']), rational(cert['upper'])
    sigma = [list(map(rational, x)) for x in cert['max_strategy']]
    tau = [list(map(rational, x)) for x in cert['min_strategy']]
    if len(h) != n or len(sigma) != n or len(tau) != n or lower > upper:
        raise ValueError('Malformed certificate')
    k = cert['accuracy_bits']
    if not isinstance(k, int) or k < 0 or upper - lower > F(1, 2**k):
        raise ValueError('The claimed accuracy does not hold')
    checks = 0
    margins = []
    for i in range(n):
        if len(sigma[i]) != len(r[i]) or len(tau[i]) != len(r[i][0]):
            raise ValueError('Wrong strategy dimensions')
        for distribution in [sigma[i], tau[i]]:
            if any(x < 0 for x in distribution) or sum(distribution) != 1:
                raise ValueError('Not a probability distribution')
        m = [[r[i][a][b] + sum(p[i][a][b][j] * h[j] for j in range(n))
              for b in range(len(r[i][0]))]
             for a in range(len(r[i]))]
        for b in range(len(r[i][0])):
            margin = sum(sigma[i][a] * m[a][b] for a in range(len(r[i])))
            margin -= h[i] + lower
            if margin < 0:
                raise ValueError('Max guarantee fails')
            margins.append(margin)
            checks += 1
        for a in range(len(r[i])):
            margin = h[i] + upper
            margin -= sum(tau[i][b] * m[a][b] for b in range(len(r[i][0])))
            if margin < 0:
                raise ValueError('Min guarantee fails')
            margins.append(margin)
            checks += 1
    all_numbers = h + [lower, upper]
    all_numbers += [v for row in sigma + tau for v in row]
    max_bits = max(max(abs(v.numerator).bit_length(), v.denominator.bit_length())
                   for v in all_numbers)
    return {'valid': True, 'states': n, 'linear_inequalities_checked': checks,
            'accuracy_bits': k, 'interval_width': str(upper - lower),
            'minimum_margin': str(min(margins)),
            'maximum_numerator_or_denominator_bits': max_bits,
            'bias_span': str(max(h) - min(h))}


def exact_example(k=40, transient_bits=None):
    """Dyadic approximation to the explicit value (sqrt(41)-5)/16."""
    bits = k + 8
    sqrt_lower = F(isqrt(41 << (2 * bits)), 1 << bits)
    x = (sqrt_lower - 5) / 4
    assert x > 0 and 2*x*x + 5*x - 2 <= 0
    p1 = 1 / (3 + x)
    strategy = [p1, 1-p1]
    matrix_value = (x+2) / (2*x+6)
    e = [matrix_value - 3*x/4, x/4]
    lower, upper = min(e), max(e)
    r = [[[F(1), F(0)], [F(0), F(1,2)]], [[F(0)]]]
    p = [[[[F(3,4), F(1,4)], [F(1,4), F(3,4)]],
          [[F(1,4), F(3,4)], [F(1,4), F(3,4)]]],
         [[[F(1,4), F(3,4)]]]]
    h = [x, F(0)]
    sigma = [strategy, [F(1)]]
    tau = [strategy, [F(1)]]
    if transient_bits is not None:
        tiny = F(1, 2**transient_bits)
        for state in p:
            for mat in state:
                for row in mat:
                    row.append(F(0))
        r.append([[F(1)]])
        p.append([[[tiny, F(0), 1-tiny]]])
        h.append(x + (1-lower) / tiny)
        sigma.append([F(1)])
        tau.append([F(1)])

    def strings(obj):
        return [strings(y) for y in obj] if isinstance(obj, list) else str(obj)

    game = {'rewards': strings(r), 'transitions': strings(p)}
    cert = {'accuracy_bits': k, 'bias': strings(h),
            'lower': str(lower), 'upper': str(upper),
            'max_strategy': strings(sigma), 'min_strategy': strings(tau)}
    record = {'name': 'irrational_two_state' if transient_bits is None else
              'irrational_core_with_long_transient',
              'game': game, 'certificate': cert, 'reference_state': 0,
              'exact_common_value': '(sqrt(41)-5)/16'}
    if transient_bits is not None:
        record['escape_probability'] = str(F(1, 2**transient_bits))
        record['mean_time_to_exit_transient_state'] = str(2**transient_bits)
    return record


def brute_pure_reaches(game, target):
    """Small-instance check only; not the polynomial recognition algorithm."""
    r, p = decode_game(game)
    n = len(r)
    for selected in product(*(list(action_pairs(r, i)) for i in range(n))):
        reachable = {target}
        while True:
            enlarged = reachable | {
                i for i in range(n)
                if any(p[i][selected[i][0]][selected[i][1]][j] > 0
                       for j in reachable)}
            if enlarged == reachable:
                break
            reachable = enlarged
        if len(reachable) != n:
            return False
    return True


def support_checks():
    rng = random.Random(61719)
    count = 0
    for _ in range(100):
        n = rng.choice([2, 3])
        rewards, transitions = [], []
        for i in range(n):
            rewards.append([['0', '0'], ['0', '0']])
            state = []
            for a in range(2):
                mat = []
                for b in range(2):
                    mask = rng.randrange(1, 2**n)
                    support = [j for j in range(n) if (mask >> j) & 1]
                    mat.append([str(F(1, len(support))) if j in support else '0'
                                for j in range(n)])
                state.append(mat)
            transitions.append(state)
        game = {'rewards': rewards, 'transitions': transitions}
        for target in range(n):
            fast = universal_layers(game, target)['success']
            slow = brute_pure_reaches(game, target)
            assert fast == slow
            count += 1
    return count


def run_checks():
    examples = [exact_example(40), exact_example(40, 40)]
    reports = []
    for item in examples:
        report = verify_certificate(item['game'], item['certificate'])
        report['name'] = item['name']
        report['reference_recognition'] = universal_layers(item['game'], 0)
        report['irreducible_for_every_pure_pair'] = all(
            universal_layers(item['game'], j)['success']
            for j in range(len(item['game']['rewards'])))
        reports.append(report)

    one = {'rewards': [[['2']]], 'transitions': [[[['1']]]]}
    one_cert = {'accuracy_bits': 40, 'bias': ['0'], 'lower': '2', 'upper': '2',
                'max_strategy': [['1']], 'min_strategy': [['1']]}
    one_result = verify_certificate(one, one_cert)
    assert universal_layers(one, 0)['success']

    no_anchor = {'rewards': [[['0']], [['1']]],
                 'transitions': [[[['1', '0']]], [[['0', '1']]]]}
    failures = [universal_layers(no_anchor, i) for i in range(2)]
    assert all(not r['success'] for r in failures)

    bad = copy.deepcopy(examples[0]['certificate'])
    bad['lower'] = bad['upper'] = '1'
    try:
        verify_certificate(examples[0]['game'], bad)
    except ValueError:
        mutation_rejected = True
    else:
        raise AssertionError('Unsound altered certificate was accepted')

    accuracy_checks = []
    for bits in [0, 8, 24, 64, 128]:
        item = exact_example(bits)
        accuracy_checks.append(verify_certificate(item['game'], item['certificate']))

    report = {'arithmetic': 'exact fractions; no floating-point acceptance',
              'imported_contraction_solver_implemented': False,
              'examples': reports,
              'one_state_check': one_result,
              'closed_set_failure_witnesses': failures,
              'altered_certificate_rejected': mutation_rejected,
              'random_support_tests_against_exhaustive_pure_policies': support_checks(),
              'accuracy_scaling_checks': accuracy_checks,
              'scope': 'Finite checks corroborate the supplied reductions and certificate '
                       'implementation; they do not prove the imported theorem.'}
    return examples, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if args.verify:
        data = json.loads(args.verify.read_text())
        records = data if isinstance(data, list) else [data]
        print(json.dumps([verify_certificate(x['game'], x['certificate'])
                          for x in records], indent=2))
        return
    examples, report = run_checks()
    out = Path(__file__).resolve().parents[1] / 'verification' / 'games'
    out.mkdir(parents=True, exist_ok=True)
    (out / 'game_certificates.json').write_text(json.dumps(examples, indent=2) + '\n')
    (out / 'game_checks.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
