#!/usr/bin/env python3
"""Finite examples accompanying the Poisson sieve chapter. Standard library only."""
from fractions import Fraction
from math import gcd


def terminal_sums(alphabet):
    full = sum((x - y) ** 2 for x in alphabet for y in alphabet)
    common = sum((x - x) ** 2 for x in alphabet)
    return full, common


def check_dyadic_height_chart(bound):
    # Q has degree one. A primitive fraction a/b has H=max(|a|,b).
    precision = 1
    while precision <= 2 * bound ** 2:
        precision *= 2
    values = {Fraction(a, b) for b in range(1, bound + 1)
              for a in range(-bound, bound + 1) if gcd(a, b) == 1}
    records = {}
    for y in values:
        # In lowest terms, a dyadic integer has odd denominator.
        integral = y.denominator % 2 == 1
        coordinate = y if integral else 1 / y
        residue = coordinate.numerator * pow(coordinate.denominator, -1, precision)
        record = integral, residue % precision
        assert record not in records
        records[record] = y
    assert len(records) == len(values) <= 8 * bound ** 2
    return len(records), precision


if __name__ == "__main__":
    full, common = terminal_sums([1, 2])
    assert (full, common) == (2, 0)
    print(f"Endpoint example: H_1={full}, D_1={common}")
    for bound in (1, 2, 8, 32):
        count, precision = check_dyadic_height_chart(bound)
        print(f"Height <= {bound}: {count} distinct rational numbers; "
              f"two charts modulo {precision} separate all of them")
