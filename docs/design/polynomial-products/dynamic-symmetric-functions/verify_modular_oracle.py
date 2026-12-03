"""Exact small-instance checks of the digit-table remainder index.

This uses schoolbook grid evaluation, interpolation and CRT.  The checks
exercise both multimodular lifts described in finite-field.tex and combine
interval-block remainders for patched coefficient queries. These finite tests
use direct interpolation and complete grids; they do not implement fast tree
transforms or the background checkpoint scheduler. Coefficients are in
ascending degree.
"""

from itertools import combinations, product
from math import prod
from random import Random

from coefficient_index import _divmod_monic, _evaluate, _multiply, _root_product


def primes_until(bound, minimum):
    """Distinct primes at least minimum, until their product exceeds bound."""
    primes = []
    modulus = 1
    candidate = max(2, minimum)
    while modulus <= bound:
        divisor = 2
        while divisor * divisor <= candidate and candidate % divisor:
            divisor += 1
        if divisor * divisor > candidate:
            primes.append(candidate)
            modulus *= candidate
        candidate += 1
    return primes


def crt(residues, primes):
    value, modulus = 0, 1
    for residue, prime in zip(residues, primes, strict=True):
        digit = (residue - value) * pow(modulus, -1, prime) % prime
        value += modulus * digit
        modulus *= prime
    return value


def interpolate(values, p):
    """Newton interpolation at the consecutive points 0, ..., len(values)-1."""
    residuals = values[:]
    coefficients = [0] * len(values)
    basis = [1]
    for i in range(len(values)):
        for j, value in enumerate(basis):
            coefficients[j] = (coefficients[j] + residuals[0] * value) % p
        inverse = pow(i + 1, -1, p) if i + 1 < len(values) else 0
        residuals = [(b - a) * inverse % p for a, b in zip(residuals, residuals[1:])]
        basis = _multiply(basis, [-i, 1], p)
    return coefficients


def modular_power(poly, exponent, divisor, p):
    answer = _divmod_monic([1], divisor, p)[1]
    while exponent:
        if exponent % 2:
            answer = _divmod_monic(_multiply(answer, poly, p), divisor, p)[1]
        poly = _divmod_monic(_multiply(poly, poly, p), divisor, p)[1]
        exponent //= 2
    return answer


class IntegerGrid:
    """Complete tables for a fixed digit polynomial and a bounded tuple domain."""

    def __init__(self, coefficients, p, dimension, max_coordinate):
        radix = 2
        while radix**dimension < len(coefficients):
            radix += 1
        self.radix = radix
        self.dimension = dimension
        self.degree_bound = dimension * (radix - 1)
        self.max_coordinate = max_coordinate
        terms = []
        for exponent, coefficient in enumerate(coefficients):
            digits = []
            remaining = exponent
            for _ in range(dimension):
                remaining, digit = divmod(remaining, radix)
                digits.append(digit)
            if coefficient % p:
                terms.append((coefficient % p, digits))
        height = len(coefficients) * p * max_coordinate**self.degree_bound
        self.primes = primes_until(height, radix)
        self.tables = []
        for r in self.primes:
            table = {}
            for point in product(range(r), repeat=dimension):
                table[point] = sum(
                    coefficient * prod(pow(x, digit, r) for x, digit in zip(point, digits))
                    for coefficient, digits in terms
                ) % r
            self.tables.append(table)

    def evaluate(self, point):
        if len(point) != self.dimension or any(
            x < 0 or x > self.max_coordinate for x in point
        ):
            raise ValueError("tuple outside the integer grid's declared domain")
        residues = [table[tuple(x % r for x in point)]
                    for r, table in zip(self.primes, self.tables)]
        return crt(residues, self.primes)


def query_remainder(grid, divisor, p):
    h = len(divisor) - 1
    curves = [_divmod_monic([0, 1], divisor, p)[1]]
    for _ in range(1, grid.dimension):
        curves.append(modular_power(curves[-1], grid.radix, divisor, p))
    degree = grid.degree_bound * (h - 1)
    height = grid.radix**grid.dimension * p * (h * p)**grid.degree_bound
    auxiliaries = primes_until(height, degree + 1)
    if max(auxiliaries) - 1 > grid.max_coordinate:
        raise ValueError("auxiliary prime exceeds the integer grid's declared domain")
    by_prime = []
    for ell in auxiliaries:
        values = []
        for point in range(degree + 1):
            coordinates = [_evaluate(curve, point, ell) for curve in curves]
            values.append(grid.evaluate(coordinates) % ell)
        by_prime.append(interpolate(values, ell))
    coefficients = [crt(row, auxiliaries) % p for row in zip(*by_prime)]
    return _divmod_monic(coefficients, divisor, p)[1]



class PrimeCoefficientSnapshot:
    """Tiny dyadic, digit-table snapshot supporting arbitrary coefficient order."""

    def __init__(self, roots, p):
        self.roots = [a % p for a in roots]
        self.p = p
        self.coefficients = _root_product(self.roots, p)
        length = len(self.coefficients)
        capacity = 1 << (length - 1).bit_length()
        padded = self.coefficients + [0] * (capacity - length)
        self.blocks = {}
        size = 1
        while size <= capacity:
            for start in range(0, capacity, size):
                self.blocks[start, size] = IntegerGrid(
                    padded[start:start + size], p, 2, 250
                )
            size *= 2

    def coefficient(self, order, patch):
        if not 0 <= order < len(self.coefficients):
            raise IndexError("coefficient order out of bounds")
        if not patch:
            return self.coefficients[order]
        p = self.p
        denominator = _root_product((self.roots[i] for i in patch), p)
        numerator = _root_product(patch.values(), p)
        residue = [0] * len(patch)
        # Decompose the true coefficient suffix into aligned dyadic intervals.
        start = order + 1
        end = len(self.coefficients)
        while start < end:
            size = start & -start
            while start + size > end:
                size //= 2
            local = query_remainder(self.blocks[start, size], denominator, p)
            shift = modular_power([0, 1], start - order - 1, denominator, p)
            term = _divmod_monic(_multiply(local, shift, p), denominator, p)[1]
            for i, value in enumerate(term):
                residue[i] = (residue[i] + value) % p
            start += size
        correction = _divmod_monic(_multiply(residue, numerator, p), denominator, p)[1]
        coefficient = correction[-1] if len(correction) == len(patch) else 0
        return (self.coefficients[order] + coefficient) % p


def check_coefficients():
    """Independently enumerate signed elementary symmetric sums for each order."""
    rng = Random(9457)
    checked = 0
    for p in (2, 7, 101):
        for roots in ([0, 1, 1, 2, 4, 2], [2, 0, 5, 2, 3, 3, 6]):
            snapshot = PrimeCoefficientSnapshot(roots, p)
            patches = [{}, {0: 1}, {1: 0, 2: 0}, {i: roots[i] for i in (0, 2, 4)}]
            for h in range(1, 5):
                for _ in range(2):
                    patches.append({i: rng.randrange(p) for i in rng.sample(range(len(roots)), h)})
            for patch in patches:
                updated = [patch.get(i, value) % p for i, value in enumerate(roots)]
                for order in range(len(roots) + 1):
                    count = len(roots) - order
                    expected = (-1)**count * sum(
                        prod(terms) for terms in combinations(updated, count)
                    ) % p
                    actual = snapshot.coefficient(order, patch)
                    assert actual == expected, (p, roots, patch, order, actual, expected)
                    checked += 1
    return checked


def main():
    rng = Random(711029)
    queries = 0
    repeated = 0
    for p in (2, 3, 7, 101):
        for dimension, length in ((2, 3), (2, 8), (3, 6)):
            coeffs = [rng.randrange(p) for _ in range(length - 1)] + [1]
            # The selected auxiliary primes in this finite suite are below 250.
            grid = IntegerGrid(coeffs, p, dimension, 250)
            for h in range(1, 5):
                divisors = [[rng.randrange(p) for _ in range(h)] + [1]
                            for _ in range(3)]
                for root in (0, 1, p - 1):
                    divisors.append(_root_product([root] * h, p))
                    repeated += int(h > 1)
                for divisor in divisors:
                    answer = query_remainder(grid, divisor, p)
                    expected = _divmod_monic(coeffs, divisor, p)[1]
                    assert answer == expected, (p, coeffs, divisor, answer, expected)
                    queries += 1
    print(f"Passed {queries} polynomial remainder queries across four primes, "
          f"including {repeated} repeated-root moduli.")
    checked = check_coefficients()
    print(f"Passed {checked} dyadic finite-field coefficient queries against signed subset sums.")


if __name__ == "__main__":
    main()
