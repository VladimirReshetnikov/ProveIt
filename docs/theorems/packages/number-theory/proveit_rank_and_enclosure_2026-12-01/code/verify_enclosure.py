#!/usr/bin/env python3
"""Check finite algebraic ingredients of the critical-modulus enclosure proof.

Exact integer/Fraction checks: boundary matching and isotropic Fourier shells.
Floating-point diagnostics: dyadic sequence tails and finite derivative bounds.
These do not certify an infinite-series theorem or universal non-enclosure.
"""
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path


def first_nonzero_positive(k):
    return next((a > 0 for a in k if a), False)


def shell(d, radius):
    return [k for k in product(range(-2 * radius + 1, 2 * radius), repeat=d)
            if radius <= max(map(abs, k)) < 2 * radius and first_nonzero_positive(k)]


def profile(j, alpha, beta):
    # omega(2^-j) with logs evaluated directly: avoids underflow at fine scales.
    u = j * math.log(2)
    return (1 + u) ** (-alpha) * math.log(math.e + u) ** (-beta)


def main():
    root = Path(__file__).resolve().parent.parent
    evidence = root / 'evidence'
    evidence.mkdir(exist_ok=True)
    reflections = []
    for m in range(1, 11):
        coefficients = [(-1) ** (ell - 1) * ell * math.comb(m + 2, ell + 1)
                        for ell in range(1, m + 2)]
        moments = [sum(c * (-ell) ** j for ell, c in enumerate(coefficients, 1))
                   for j in range(m + 1)]
        assert moments == [1] * (m + 1)
        reflections.append({'derivative_order': m, 'coefficients': coefficients,
                            'boundary_matching_moments': moments})
    shells = []
    for m, radii in [(1, [1, 2, 4, 8]), (2, [1, 2, 3]), (3, [1, 2])]:
        d = 2 * m
        for radius in radii:
            frequencies = shell(d, radius)
            n = len(frequencies)
            expected_n = ((4 * radius - 1) ** d - (2 * radius - 1) ** d) // 2
            assert n == expected_n
            energy_weight = sum(sum(x * x for x in k) ** m for k in frequencies)
            gram = [[sum(k[i] * k[j] for k in frequencies)
                     for j in range(d)] for i in range(d)]
            trace = sum(gram[i][i] for i in range(d))
            assert all(gram[i][j] == (trace // d if i == j else 0)
                       for i in range(d) for j in range(d))
            assert trace % d == 0
            # Set c_k^2=1/W_m: the order-m shell energy is exactly one.
            assert sum(Fraction(sum(x * x for x in k) ** m, energy_weight)
                       for k in frequencies) == 1
            shells.append({'derivative_order': m, 'dimension': d, 'radius': radius,
                           'half_shell_count': n, 'order_m_energy_weight': energy_weight,
                           'first_derivative_gram_without_2pi_factor':
                               [[str(Fraction(x, energy_weight)) for x in row] for row in gram],
                           'coefficient_l1_mass_per_unit_shell_energy': n / math.sqrt(energy_weight)})
    sequences = []
    for alpha, beta in [(0.4, 0), (0.5, 0), (0.5, 1), (0.5, 1.2), (0.6, 0), (1.1, 0)]:
        block_count = 10
        top = 1 << block_count
        energy = [0.0] * top
        delta = []
        for q in range(block_count):
            dq = profile(1 << (q + 1), alpha, beta) ** 2 - profile(1 << (q + 2), alpha, beta) ** 2
            assert dq >= 0
            delta.append(dq)
            for j in range(1 << q, 1 << (q + 1)):
                energy[j] = dq / (1 << q)
        tail, largest_ratio = 0.0, 0.0
        for j in range(top - 1, 0, -1):
            tail += energy[j]
            ratio = tail / profile(j, alpha, beta) ** 2
            assert ratio <= 1 + 1e-12
            largest_ratio = max(largest_ratio, ratio)
        largest_increment_ratio = 0.0
        for J in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 900]:
            bound = sum(e * (1.0 if j >= J else math.ldexp(1.0, 2 * (j - J)))
                        for j, e in enumerate(energy))
            largest_increment_ratio = max(largest_increment_ratio,
                                           bound / profile(J, alpha, beta) ** 2)
        l1 = sum(math.sqrt(e) for e in energy)
        by_blocks = sum(math.sqrt((1 << q) * delta[q]) for q in range(block_count))
        assert math.isclose(l1, by_blocks, rel_tol=1e-12)
        sequences.append({'alpha': alpha, 'beta': beta, 'fine_scale_index_max': top - 1,
                          'partial_l1_sum': l1, 'partial_l2_energy': sum(energy),
                          'maximum_tail_ratio': largest_ratio,
                          'maximum_tested_increment_energy_ratio': largest_increment_ratio,
                          'analytic_phase_from_proved_integral_test':
                              'enclosure' if alpha > .5 or (alpha == .5 and beta > 1) else 'flat_counterexample'})
    result = {'status': 'PASS', 'reflection_checks': reflections,
              'isotropic_shell_checks': shells, 'sequence_diagnostics': sequences,
              'scope': 'Finite algebraic identities and numerical diagnostics only; necessity, sufficiency and null intersections are proved in the paper.'}
    (evidence / 'enclosure_verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'reflection_orders': len(reflections),
                      'isotropic_shells': len(shells), 'sequence_examples': len(sequences),
                      'scope': result['scope']}, indent=2))


if __name__ == '__main__':
    main()
