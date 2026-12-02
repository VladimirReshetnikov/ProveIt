#!/usr/bin/env python3
"""Exact finite checks for the fixed rank-one circulant reduction (stdlib only)."""
from functools import lru_cache
from fractions import Fraction
from itertools import permutations, product
from math import factorial, isqrt


def permanent(matrix):
    """Subset dynamic program on columns, with the row fixed by the subset size."""
    size = len(matrix)
    values = [0] * (1 << size)
    values[0] = 1
    for mask in range(1, 1 << size):
        row = matrix[mask.bit_count() - 1]
        remaining = mask
        value = 0
        while remaining:
            bit = remaining & -remaining
            value += row[bit.bit_length() - 1] * values[mask ^ bit]
            remaining -= bit
        values[mask] = value
    return values[-1]


def hafnian(matrix):
    """Pair the least remaining vertex with each possible partner."""

    @lru_cache(None)
    def pair(remaining):
        if not remaining:
            return 1
        first_bit = remaining & -remaining
        first_index = first_bit.bit_length() - 1
        rest = remaining ^ first_bit
        candidates = rest
        value = 0
        while candidates:
            bit = candidates & -candidates
            value += matrix[first_index][bit.bit_length() - 1] * pair(rest ^ bit)
            candidates ^= bit
        return value

    return pair((1 << len(matrix)) - 1)


def direct_permanent(matrix):
    return sum(
        product_for_permutation(matrix, permutation)
        for permutation in permutations(range(len(matrix)))
    )


def product_for_permutation(matrix, permutation):
    value = 1
    for row, column in enumerate(permutation):
        value *= matrix[row][column]
    return value


def positions(source_order):
    left_positions = list(range(source_order))
    right_positions = [
        source_order * source_order + source_order * column
        for column in range(source_order)
    ]
    return left_positions, right_positions


def distance(left_index, right_index, size):
    step = abs(left_index - right_index)
    return min(step, size - step)


def matrix_for(source_matrix, size, scale):
    source_order = len(source_matrix)
    left, right = positions(source_order)
    support = set(left + right)
    directions = {
        distance(left[row], right[column], size): source_matrix[row][column]
        for row in range(source_order) for column in range(source_order)
    }
    return [
        [scale * directions.get(distance(row, column, size), 0)
         + int(row not in support and column not in support)
         for column in range(size)]
        for row in range(size)
    ]


def odd_factorial(limit):
    value = 1
    for factor in range(1, limit + 1, 2):
        value *= factor
    return value


def check_geometry():
    for source_order in range(1, 101):
        minimum_size = 4 * source_order**2 - 2 * source_order + 1
        for size in [minimum_size, minimum_size + 1, 4 * source_order**2 + 7]:
            left, right = positions(source_order)
            across = {
                distance(left_index, right_index, size)
                for left_index in left for right_index in right
            }
            within = {
                distance(first, second, size)
                for group in (left, right) for first in group for second in group
            }
            assert len(across) == source_order**2 and not across.intersection(within)


def check_digit(source_matrix, size):
    source_order = len(source_matrix)
    complement_size = size - 2 * source_order
    largest = max(abs(value) for row in source_matrix for value in row)
    # The base exceeds each possible nonnegative target coefficient; lower
    # powers vanish algebraically. This also works for signed test matrices
    # when the input permanent is nonnegative.
    base = factorial(size) * (1 + largest)**size + 1
    matrix = matrix_for(source_matrix, size, base)
    expected = direct_permanent(source_matrix)
    permanent_value = permanent(matrix)
    hafnian_value = hafnian(matrix)
    permanent_quotient, permanent_remainder = divmod(
        permanent_value, base**(2 * source_order)
    )
    hafnian_quotient, hafnian_remainder = divmod(hafnian_value, base**source_order)
    assert permanent_remainder == hafnian_remainder == 0
    permanent_digit = permanent_quotient % base
    hafnian_digit = hafnian_quotient % base
    assert permanent_digit == factorial(complement_size) * expected**2
    assert hafnian_digit == (odd_factorial(complement_size - 1) * expected) % base
    quotient, remainder = divmod(permanent_digit, factorial(complement_size))
    assert remainder == 0 and isqrt(quotient) == abs(expected)
    return expected, permanent_digit, hafnian_digit


def check_square_recovery():
    # Independently interpolate per(I+tX)^2 from exact integer evaluations.
    # Forward differences <-> falling factorials convert to monomials.
    matrices = [
        [[2, -1], [3, 4]],
        [[1, 1, 2], [3, -2, 0], [0, 1, -1]],
        [[1, 2, 3, 4], [0, 1, 1, 0], [-1, 3, 0, 2], [0, 2, 1, 1]],
    ]
    for source_matrix in matrices:
        source_order = len(source_matrix)
        forward_differences = [
            direct_permanent([
                [int(row == column) + parameter * source_matrix[row][column]
                 for column in range(source_order)]
                for row in range(source_order)
            ])**2
            for parameter in range(2 * source_order + 1)
        ]
        square_coefficients = [Fraction(0)] * (2 * source_order + 1)
        binomial_basis = [Fraction(1)]
        for degree in range(2 * source_order + 1):
            for exponent, coefficient in enumerate(binomial_basis):
                square_coefficients[exponent] += forward_differences[0] * coefficient
            forward_differences = [
                right - left
                for left, right in zip(forward_differences, forward_differences[1:])
            ]
            next_basis = [Fraction(0)] * (len(binomial_basis) + 1)
            for exponent, coefficient in enumerate(binomial_basis):
                next_basis[exponent] -= Fraction(degree, degree + 1) * coefficient
                next_basis[exponent + 1] += coefficient / (degree + 1)
            binomial_basis = next_basis

        root_coefficients = [Fraction(1)]
        for degree in range(1, source_order + 1):
            middle_terms = sum(
                root_coefficients[index] * root_coefficients[degree - index]
                for index in range(1, degree)
            )
            root_coefficients.append((square_coefficients[degree] - middle_terms) / 2)
        assert root_coefficients[-1] == direct_permanent(source_matrix)


if __name__ == "__main__":
    check_geometry()
    print("Passed 300 cyclic-distance layouts, including each minimal size for n=1..100.")
    for bits in product((0, 1), repeat=4):
        check_digit([list(bits[:2]), list(bits[2:])], 14)
    print("Passed single-query digit extraction for all 16 binary 2-by-2 inputs at N=14.")
    print(
        "Worked example (permanent, permanent digit, hafnian digit):",
        check_digit([[1, 2], [3, 4]], 14),
    )
    assert check_digit([[-1, 0], [0, 1]], 14)[0] == -1
    print("Passed signed test with a negative hafnian coefficient.")
    check_square_recovery()
    print("Passed exact square recovery in orders 2, 3, and 4.")
