"""Exact full distributions on small optical circuits containing both star types.

Use only the standard library. Integer transfer matrices are obtained by
removing the endpoint-dependent powers of sqrt(2) described in the proof.
Enumerate every final occupation, including collisions, and check normalization,
the stated common denominator and the signed matching identity.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod


def permanent(rows):
    return sum(prod(row[j] for row, j in zip(rows, order))
               for order in permutations(range(len(rows))))


def support_family(signs):
    # Each item specifies its input vertices and output vertices. Their order
    # within the tuple is the port order at a two-edge star.
    groups = [((0,), (1, 2)), ((1, 2), (0,)),
              ((0,), (0,)), ((1,), (1,)), ((2,), (2,))]
    n = 3
    mode_count = 2 * len(groups)
    row_ports = [[] for _ in range(n)]
    col_ports = [[] for _ in range(n)]
    weights = [[0] * n for _ in range(n)]
    for group, (left, right) in enumerate(groups):
        sign = signs[group - 2] if group >= 2 else 1
        offset = (1 if sign < 0 else 0) + 2 * group
        for j, u in enumerate(left):
            row_ports[u].append(offset + j)
        for j, v in enumerate(right):
            col_ports[v].append(offset + j)
        for u in left:
            for v in right:
                weights[u][v] = sign

    # State vectors here are integer numerators for ONE designated input.
    # The stripped denominator depends only on input and output indices.
    numerator = [[0] * n for _ in range(mode_count)]
    measured = [p[0] for p in col_ports]
    split_input_count = sum(len(p) == 2 for p in row_ports)
    merged = {p for ports in col_ports if len(ports) == 2 for p in ports}
    for u, ports in enumerate(row_ports):
        vector = [int(p in ports) for p in range(mode_count)]
        layer_pairs = [[(2 * i, 2 * i + 1) for i in range(len(groups))],
                       [tuple(ports) for ports in col_ports if len(ports) == 2]]
        for layer in layer_pairs:
            for a, b in layer:
                old_a, old_b = vector[a], vector[b]
                vector[a], vector[b] = old_a + old_b, old_a - old_b
        for v, value in enumerate(vector):
            numerator[v][u] = value

    total_mass = Fraction(0)
    output_count = 0
    for sample in combinations_with_replacement(range(mode_count), n):
        repeated = [numerator[v] for v in sample]
        multiplicity = prod(factorial(s) for s in Counter(sample).values())
        signed_sum = permanent(repeated)
        assert signed_sum % multiplicity == 0
        exponent = n + split_input_count + sum(v in merged for v in sample)
        probability = Fraction(signed_sum ** 2, multiplicity * (2 ** exponent))
        assert (probability * (2 ** (3 * n))).denominator == 1
        total_mass += probability
        if sample == tuple(sorted(measured)):
            assert probability == Fraction(permanent(weights) ** 2, 2 ** exponent)
        output_count += 1
    assert total_mass == 1
    return output_count


if __name__ == '__main__':
    total = sum(support_family(signs) for signs in product([-1, 1], repeat=3))
    print(f'{total} occupation probabilities verified across 8 signed circuits.')
    print('Every distribution has mass 1 and is integral on the 2^9 grid.')
