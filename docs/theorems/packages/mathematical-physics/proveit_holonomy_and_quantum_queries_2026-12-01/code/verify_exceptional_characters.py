#!/usr/bin/env python3
"""Independent exact verification of the degree-nine character certificates.

This uses the Frobenius/Vandermonde coefficient formula, not the
Murnaghan--Nakayama recurrence in verify_quantum_queries.py.  It requires
only the Python standard library.  Finite certificates do not prove the
accepted universal tensor-square or staircase input theorems.
"""

from collections import Counter
from itertools import permutations
from math import factorial, prod
from pathlib import Path
import json


def partitions(n, ceiling=None):
    if n == 0:
        return [()]
    if ceiling is None:
        ceiling = n
    return [(a,) + tail
            for a in range(min(n, ceiling), 0, -1)
            for tail in partitions(n - a, a)]


def frobenius_character(lam, cycle_type):
    """Coefficient of x^(lambda+delta) in Vandermonde(x)*p_cycle(x).

    With r=len(lambda), the Vandermonde determinant is
    det[x_i^(r-j)]_(i,j=1..r).  Its permutation expansion shows that the
    desired power-sum coefficient has exponent lambda_i-i+sigma(i).
    All operations here are exact integer additions and multiplications.
    """
    r = len(lam)
    power_sum_product = {(0,) * r: 1}
    for cycle_length in cycle_type:
        updated = {}
        for exponent, coefficient in power_sum_product.items():
            for j in range(r):
                shifted = list(exponent)
                shifted[j] += cycle_length
                shifted = tuple(shifted)
                updated[shifted] = updated.get(shifted, 0) + coefficient
        power_sum_product = updated

    answer = 0
    for permutation in permutations(range(1, r + 1)):
        target = tuple(lam[i] - (i + 1) + permutation[i]
                       for i in range(r))
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(r) for j in range(i + 1, r))
        answer += (-1) ** inversions * power_sum_product.get(target, 0)
    return answer


def main():
    output_root = Path(__file__).resolve().parents[1]
    cycle_types = partitions(9)
    shapes = [(5, 1, 1, 1, 1), (3, 3, 3), (4, 3, 1, 1)]
    character_rows = {
        shape: [frobenius_character(shape, cycle) for cycle in cycle_types]
        for shape in shapes
    }
    class_sizes = [factorial(9) // prod(j ** count * factorial(count)
                                      for j, count in Counter(cycle).items())
                   for cycle in cycle_types]
    h, r, v = (character_rows[shape] for shape in shapes)
    dimensions = [h[-1], r[-1], v[-1]]
    assert dimensions == [70, 42, 216]

    gram = [[sum(size * x * y for size, x, y in
                 zip(class_sizes, character_rows[a], character_rows[b]))
             for b in shapes] for a in shapes]
    assert gram == [[factorial(9) if i == j else 0 for j in range(3)]
                    for i in range(3)]

    zero_numerator = sum(size * x * x * y
                         for size, x, y in zip(class_sizes, h, r))
    cubic_sum = sum(size * abs(x) ** 3
                    for size, x in zip(class_sizes[:-1], v[:-1]))
    assert zero_numerator == 0
    assert cubic_sum == 833760
    assert 216 ** 3 - cubic_sum > factorial(9)

    main_report = json.loads((output_root / 'data' /
                              'quantum_query_checks.json').read_text())
    for record in main_report['degree_nine_zero_certificate']:
        i = cycle_types.index(tuple(record['cycle_type']))
        assert (h[i], r[i], class_sizes[i]) == (
            record['hook_character'], record['rectangle_character'],
            record['class_size'])
    for record in main_report['degree_nine_cube_certificate']:
        i = cycle_types.index(tuple(record['cycle_type']))
        assert (v[i], class_sizes[i]) == (record['character'],
                                        record['class_size'])

    expected_zero_support = {cycle for cycle, size, x, y in
                             zip(cycle_types, class_sizes, h, r)
                             if size * x * x * y}
    recorded_zero_support = {
        tuple(record['cycle_type']) for record in
        main_report['degree_nine_zero_certificate']}
    expected_cube_support = {cycle for cycle, x in
                             zip(cycle_types[:-1], v[:-1]) if x}
    recorded_cube_support = {
        tuple(record['cycle_type']) for record in
        main_report['degree_nine_cube_certificate']}
    assert expected_zero_support == recorded_zero_support
    assert expected_cube_support == recorded_cube_support

    report = {
        'status': 'passed',
        'method': 'Frobenius character formula via Vandermonde determinant and power-sum coefficients',
        'arithmetic': 'exact integers; Python standard library',
        'independent_of': 'Murnaghan--Nakayama recurrence used by the primary verifier',
        'degree': 9,
        'number_of_conjugacy_classes': len(cycle_types),
        'partitions': shapes,
        'dimensions': dimensions,
        'weighted_character_gram_matrix': gram,
        'hook_square_rectangle_character_numerator': zero_numerator,
        'nonidentity_absolute_cubic_sum': cubic_sum,
        'regular_representation_margin_numerator': 216 ** 3 - cubic_sum,
        'group_order': factorial(9),
        'all_printed_certificate_entries_and_supports_match': True,
        'character_rows': [
            {'cycle_type': cycle, 'class_size': size,
             'hook_character': x, 'rectangle_character': y,
             'triple_oracle_character': z}
            for cycle, size, x, y, z in
            zip(cycle_types, class_sizes, h, r, v)],
        'scope': 'Finite exceptional-degree certificates only. Does not verify imported tensor-square inputs, arbitrary-degree conclusions, or asymptotic analysis.',
    }
    destination = output_root / 'verification' / 'independent_character_checks.json'
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print('Independent Frobenius character checks passed.')
    print('Dimensions: 70, 42, 216; missing-square numerator: 0; cubic sum: 833760.')
    print('Both primary certificate tables, including their complete supports, agree.')
    print('Saved', destination)


if __name__ == '__main__':
    main()
