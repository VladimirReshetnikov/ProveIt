#!/usr/bin/env python3
"""Independent exhaustive truth-table and randomized checks of rank_spectrum.

Exhaustively enumerates all quadratics and the cubic coset abc+RM(2,r) for
r<=6 using Gray-code truth tables, independently of the elimination code.
Linear-coordinate invariance reduces all nonzero decomposable cubic parts
to abc. Finite checks support, and do not replace, the paper's general proof.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import random
import time

from rank_spectrum import (Quadratic, biases, decode, encode, exact_sum, parity,
                           spectrum, translate, value, witness)


def truth_mask(n, monomial):
    return sum(1 << x for x in range(1 << n)
               if all((x >> i) & 1 for i in monomial))


def exhaustive_weights(n, cubic):
    generators = [truth_mask(n, [])]
    generators += [truth_mask(n, [i]) for i in range(n)]
    generators += [truth_mask(n, [i, j]) for i in range(n) for j in range(i + 1, n)]
    table = truth_mask(n, [0, 1, 2]) if cubic else 0
    counts = Counter({table.bit_count(): 1})
    for serial in range(1, 1 << len(generators)):
        table ^= generators[(serial & -serial).bit_length() - 1]
        counts[table.bit_count()] += 1
    return dict(sorted(counts.items()))


def brute_sum(q, forms):
    return sum(1 - 2 * value(q, forms, x) for x in range(1 << q.n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent.parent / 'evidence')
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    started, exhaustive = time.perf_counter(), []
    for n in range(7):
        quadratic = exhaustive_weights(n, False)
        cubic = exhaustive_weights(n, True) if n >= 3 else {}
        actual = sorted(set(quadratic) | set(cubic))
        assert actual == spectrum(n), (n, actual, spectrum(n))
        entry = {'variables': n, 'quadratics_tested': sum(quadratic.values()),
                 'cubic_coset_tested': sum(cubic.values()), 'weights': actual,
                 'quadratic_weight_distribution': quadratic,
                 'cubic_weight_distribution': cubic}
        exhaustive.append(entry)
    rng, random_cases = random.Random(20261201), 0
    for n, repeats in [(0, 10), (1, 30), (2, 50), (3, 100), (4, 200),
                       (5, 300), (6, 300), (8, 200), (10, 100), (12, 50), (16, 10)]:
        for _ in range(repeats):
            q = Quadratic.from_terms(n, rng.randrange(2),
                    [i for i in range(n) if rng.randrange(2)],
                    [(i, j) for i in range(n) for j in range(i + 1, n) if rng.randrange(2)])
            forms = tuple(rng.randrange(1 << n) for _ in range(3))
            target = brute_sum(q, forms)
            observed, certificate = exact_sum(q, forms, trace=True)
            assert target == observed
            assert Fraction(observed, 1 << n) in biases(n)
            t = rng.randrange(1 << n)
            tq, tf = translate(q, forms, t)
            assert exact_sum(tq, tf) == target
            for x in range(min(1 << n, 16)):
                assert value(tq, tf, x) == value(q, forms, x ^ t)
            assert encode(*decode(encode(q, forms))) == encode(q, forms)
            random_cases += 1
    # Verify witnesses well beyond exhaustive dimensions, including fixed q(0).
    witness_cases = 0
    degree1024 = []
    for n in [3, 4, 5, 6, 7, 8, 9, 10, 25, 64]:
        for b in biases(n):
            q, forms = witness(n, b)
            sign_sum = exact_sum(q, forms)
            assert Fraction(sign_sum, 1 << n) == b
            for c in [0, 1]:
                if abs(b) == 1 and c != int(b < 0):
                    continue
                qc, fc = witness(n, b, base_rank=c)
                assert value(qc, fc, 0) == c
                assert exact_sum(qc, fc) == sign_sum
                witness_cases += 1
            if n == 10:
                degree1024.append({'rank': ((1 << n) - sign_sum) // 2,
                                  'bias': str(b), 'pattern': encode(q, forms)})
    degree1024.sort(key=lambda x: x['rank'])
    # Independent Walsh and direct-subspace counts for the five-value witness.
    q = Quadratic.from_terms(4, 0, [1, 3], [(1, 2), (0, 3)])
    forms = (1, 2, 4)
    walsh, subfields = [], []
    for a in range(16):
        w = sum((1 - 2 * value(q, forms, x)) * (1 - 2 * parity(a & x))
                for x in range(16))
        walsh.append(w)
        if a:
            direct_rank = sum(value(q, forms, x) for x in range(16) if parity(a & x) == 0)
            formula_rank = (16 - walsh[0] - w) // 4
            assert direct_rank == formula_rank
            subfields.append({'nonzero_character': a, 'walsh': w, 'rank': direct_rank})
    assert walsh[0] == 0
    assert Counter(x['rank'] for x in subfields) == {2: 1, 3: 6, 4: 5, 5: 2, 6: 1}
    five = {'pattern': encode(q, forms), 'total_rank': 8, 'walsh': walsh,
            'subfields': subfields, 'rank_multiplicities': dict(sorted(Counter(x['rank'] for x in subfields).items()))}
    for n in [5, 6, 8]:
        qn = Quadratic.from_terms(n, 0, [1, 3], [(1, 2), (0, 3)])
        hist = Counter()
        for a in range(1, 1 << n):
            qa = Quadratic(n, qn.constant, qn.linear ^ a, qn.rows)
            w = exact_sum(qa, forms)
            hist[((1 << n) - w) // 4] += 1
        scale = 1 << (n - 4)
        expected = {2 * scale: 1, 3 * scale: 6, 4 * scale: (1 << n) - 11,
                    5 * scale: 2, 6 * scale: 1}
        assert hist == expected
    certificate_pattern = witness(10, Fraction(3, 16))
    s, cert = exact_sum(*certificate_pattern, trace=True)
    certified = {'pattern': encode(*certificate_pattern), 'sign_sum': s,
                 'weight': (1024 - s) // 2, 'fibers': cert}
    report = {'status': 'PASS', 'seed': 20261201,
              'exhaustive': exhaustive,
              'total_exhaustive_functions': sum(x['quadratics_tested'] + x['cubic_coset_tested'] for x in exhaustive),
              'random_elimination_and_translation_cases': random_cases,
              'fixed_base_rank_witness_cases': witness_cases,
              'five_value_witness': five,
              'elapsed_seconds': round(time.perf_counter() - started, 3),
              'scope': 'Exact finite Boolean calculations. No elliptic curve ranks or analytic theorem are numerically certified.'}
    for name, payload in [('rank_verification.json', report),
                          ('degree1024_witnesses.json', degree1024),
                          ('five_subfield_example.json', five),
                          ('rank416_certificate.json', certified)]:
        (args.out / name).write_text(json.dumps(payload, indent=2) + '\n')
    (args.out / 'rank416_input.json').write_text(json.dumps(certified['pattern'], indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('exhaustive', 'five_value_witness')}, indent=2))


if __name__ == '__main__':
    main()
