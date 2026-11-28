#!/usr/bin/env python3
"""Check the integer arithmetic in the proposed unpaid Frobenius killer.

Pinned source: VladimirReshetnikov/ProveIt,
90cbcfd64f275b6e53d7bbf773391cbf0b127809,
Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Congruences/Lifting/
CupProductBound.lean, especially exists_z_pow_mem_liftIdeal.

This is a finite arithmetic stress test, not a Lean build and not verification
of A_inf ideal membership.  The report records the exact tested grids.  No
third-party modules are needed.  Run: python3 check_frobenius_killer.py
"""
from fractions import Fraction
from itertools import product
from math import factorial
from pathlib import Path
import argparse
import json
import random


def ceildiv(a, b):
    return -(-a // b)


def factorial_valuation(n, p):
    """Legendre's formula, computed using integer arithmetic."""
    out = 0
    while n:
        n //= p
        out += n
    return out


def cleared_exponent(n, p):
    return n + factorial_valuation(n, p)


def descend(A, C, p, J):
    n = A
    for _ in range(J):
        n = (n + C) // p
    return n


def check_case(p, J, w, wp, kappa, e=1):
    """Check the constant-prefix certificate, including its positive-D extension."""
    D = (p - 1) ** 2 - p * e
    assert D > 0
    power = p ** J
    B = w + (power - 1) * wp
    assert p * e * B <= D * kappa * power
    A = e * (w + kappa) // (p - 1)
    N = descend(A, e * (wp + kappa), p, J)
    G = (power - 1) // (p - 1)
    assert N == (A + e * (wp + kappa) * G) // power
    assert (p - 1) * power * N <= e * (B + kappa * power)
    assert cleared_exponent(N, p) <= kappa, (p, e, J, w, wp, kappa, A, N)


def check_variable_prefix(p, weights, w, kappa):
    """weights[t-1] bounds jumps at F^t i; descent visits these in reverse."""
    J = len(weights)
    power = p ** J
    D = p * p - 3 * p + 1
    weighted_sum = sum(p ** (J - t) * weight for t, weight in enumerate(weights, 1))
    B = w + (p - 1) * weighted_sum
    assert p * B <= D * kappa * power
    A = (w + kappa) // (p - 1)
    N = A
    for weight in reversed(weights):
        N = (N + weight + kappa) // p
    G = (power - 1) // (p - 1)
    assert N == (A + weighted_sum + kappa * G) // power
    assert (p - 1) * power * N <= B + kappa * power
    assert cleared_exponent(N, p) <= kappa


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('check_frobenius_killer_results.json'))
    args = parser.parse_args()

    # Cross-check Legendre against direct valuation of actual factorials.
    factorial_checks = 0
    for p, n in product((2, 3, 5, 7, 11, 13, 17, 19), range(501)):
        x, direct = factorial(n), 0
        while x % p == 0:
            x //= p
            direct += 1
        assert direct == factorial_valuation(n, p)
        factorial_checks += 1

    boundary_checks = 0
    for p, J, w, wp in product((3, 5, 7, 11, 13, 17, 19), range(8), range(81), range(81)):
        power = p ** J
        D = p * p - 3 * p + 1
        threshold = ceildiv(p * (w + (power - 1) * wp), D * power)
        for offset in range(9):
            check_case(p, J, w, wp, threshold + offset)
            boundary_checks += 1

    random_checks = 0
    rng = random.Random(903)
    for _ in range(100000):
        p = rng.choice((3, 5, 7, 11, 13, 17, 19, 31, 101, 1009))
        J = rng.randrange(31)
        w, wp = rng.randrange(10**18), rng.randrange(10**18)
        power = p ** J
        D = p * p - 3 * p + 1
        threshold = ceildiv(p * (w + (power - 1) * wp), D * power)
        kappa = threshold + rng.randrange(10**15)
        check_case(p, J, w, wp, kappa)
        random_checks += 1

    # Nonconstant prefixes include every list of length <= 5 with entries 0..4.
    variable_checks = 0
    for p, J in product((3, 5, 7, 11), range(6)):
        power = p ** J
        D = p * p - 3 * p + 1
        for weights in product(range(5), repeat=J):
            weighted_sum = sum(p ** (J - t) * weight for t, weight in enumerate(weights, 1))
            for extra_global_height in range(3):
                w = max(weights, default=0) + extra_global_height
                B = w + (p - 1) * weighted_sum
                threshold = ceildiv(p * B, D * power)
                for offset in range(5):
                    check_variable_prefix(p, weights, w, threshold + offset)
                    variable_checks += 1

    # Simple consumer-friendly p >= 7 bound, even when wp > w.
    simple_checks = 0
    for p, J, w, wp in product((7, 11, 13, 17, 19), range(8), range(81), range(81)):
        lower = Fraction(2 * wp, p - 1) + Fraction(2 * w, p ** (J + 1))
        kappa = ceildiv(lower.numerator, lower.denominator)
        check_case(p, J, w, wp, kappa)
        simple_checks += 1

    generalized_checks = 0
    for p, e, J, w, wp in product((3, 5, 7, 11, 13, 17, 19), range(2, 10), range(7),
                                  range(21), range(21)):
        D = (p - 1) ** 2 - p * e
        if D <= 0:
            continue
        power = p ** J
        threshold = ceildiv(p * e * (w + (power - 1) * wp), D * power)
        for offset in range(3):
            check_case(p, J, w, wp, threshold + offset, e=e)
            generalized_checks += 1

    # Countermodels to dropping the e-dependent coefficient of kappa.
    # For e=p-1, omega=omega'=1, a=kappa+1 is a fixed point of the recurrence,
    # yet its clearing cost is > kappa for every kappa. These are numerical
    # countermodels to a proposed inference, not purported actual lift ideals.
    obstruction_checks = 0
    for p, J, kappa in product((2, 3, 5, 7, 11, 13), range(13), range(101)):
        e, a = p - 1, kappa + 1
        assert p * a == a + e * (1 + kappa)
        assert a == e * (1 + kappa) // (p - 1)
        assert descend(a, e * (1 + kappa), p, J) == a
        assert cleared_exponent(a, p) > kappa
        obstruction_checks += 1

    false_extension_example = dict(p=7, e=6, J=1, omega=1, omega_prime=1, kappa=2,
                                   initial_exponent=3, descended_exponent=3, clearing_cost=3)
    q = false_extension_example
    D1 = q['p']**2 - 3*q['p'] + 1
    B = q['omega'] + (q['p']**q['J'] - 1)*q['omega_prime']
    assert q['p']*q['e']*B <= D1*q['kappa']*q['p']**q['J']
    assert q['clearing_cost'] > q['kappa']

    examples = []
    for p, J, w, wp in ((7, 5, 10**12, 1000), (7, 10, 10**12, 1000),
                         (11, 10, 10**9, 10**4), (101, 10, 10**12, 10**6)):
        D = p*p - 3*p + 1
        new_q = Fraction(p*(w+(p**J-1)*wp), D*p**J)
        old_q = Fraction((2*J+4)*wp, p-1) + Fraction(8*w, p**(J+1))
        new = ceildiv(new_q.numerator, new_q.denominator)
        old = ceildiv(old_q.numerator, old_q.denominator)
        examples.append(dict(p=p, J=J, omega=w, omega_prime=wp,
                             old_bound=str(old_q), new_bound=str(new_q),
                             bound_ratio_old_over_new=str(old_q/new_q),
                             old_kappa=old, new_kappa=new,
                             integer_ratio_old_over_new=str(Fraction(old,new))))

    coefficient_comparisons = []
    for p, J in ((7, 1), (7, 10), (7, 100), (11, 10), (101, 10)):
        D = p*p - 3*p + 1
        old_thin = Fraction(2*J+4, p-1)
        new_thin = Fraction(p*(p**J-1), D*p**J)
        old_tail = Fraction(8, p**(J+1))
        new_tail = Fraction(p, D*p**J)
        coefficient_comparisons.append(dict(p=p, J=J, old_thin=str(old_thin),
                                            new_thin=str(new_thin),
                                            thin_ratio=str(old_thin/new_thin),
                                            tail_ratio=str(old_tail/new_tail)))

    result = dict(
        status='all arithmetic checks passed',
        source_commit='90cbcfd64f275b6e53d7bbf773391cbf0b127809',
        scope='finite integer arithmetic checks only; no A_inf membership verification or Lean build',
        tests={
            'factorial_valuation_crosschecks': {'count': factorial_checks,
                'grid': 'p in [2,3,5,7,11,13,17,19], n=0..500; direct factorial valuation'},
            'unramified_exact_boundary_grid': {'count': boundary_checks,
                'grid': 'p in [3,5,7,11,13,17,19], J=0..7, omega=0..80, omega_prime=0..80, kappa=ceil(exact_bound)+0..8'},
            'large_random_cases': {'count': random_checks,
                'grid': 'seed=903; 10 primes 3..1009; J=0..30; weights<10^18; kappa=ceil(exact_bound)+offset<10^15'},
            'nonconstant_prefix_grid': {'count': variable_checks,
                'grid': 'p in [3,5,7,11]; all lists length 0..5, entries 0..4; omega=max(list)+0..2; threshold+0..4'},
            'simple_p_ge_7_bound': {'count': simple_checks,
                'grid': 'p in [7,11,13,17,19], J=0..7, omega=0..80, omega_prime=0..80'},
            'positive_D_e_ramified_extension': {'count': generalized_checks,
                'grid': 'p in [3,5,7,11,13,17,19], e=2..9 satisfying (p-1)^2>pe, J=0..6, weights=0..20, threshold+0..2'},
            'ramification_and_p_two_obstruction': {'count': obstruction_checks,
                'grid': 'p in [2,3,5,7,11,13], e=p-1, J=0..12, kappa=0..100, omega=omega_prime=1'}},
        zero_endpoint='omega=omega_prime=kappa=0 and empty prefixes J=0 are included',
        false_ramified_extension_counterexample=false_extension_example,
        examples=examples,
        coefficient_comparisons=coefficient_comparisons,
        interpretation='Linear improvement in J concerns the thin-weight coefficient. Tail-dominated ratios stay bounded. Neither check counts nor ratios imply a shorter complete GRH proof.'
    )
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'],
                      'counts': {name: item['count'] for name, item in result['tests'].items()},
                      'output': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
