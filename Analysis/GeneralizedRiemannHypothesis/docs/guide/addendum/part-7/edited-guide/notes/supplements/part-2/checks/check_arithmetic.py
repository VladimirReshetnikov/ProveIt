"""Finite illustrations for the chapter on ray primes and marked lattices.

Only the Python standard library is required. These checks do not test the
asymptotic prime-counting theorem.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def verify_even_conductors():
    for s in range(1, 9):
        n = 2**s
        modulus = 4 * n
        representatives = [pow(5, j, modulus) for j in range(n)]
        assert len(set(representatives)) == n

        # Character indexed by a sends the j-th power of 5 to exp(2 pi i a j/n).
        valuations = []
        for a in range(n):
            for j in range(s + 3):
                reduced_modulus = 2**j
                phases = {}
                for power, unit in enumerate(representatives):
                    key = min(unit % reduced_modulus, -unit % reduced_modulus)
                    phase = power * a % n
                    if key in phases and phases[key] != phase:
                        break
                    phases[key] = phase
                else:
                    valuations.append(j)
                    break
        assert valuations.count(0) == 1
        assert all(valuations.count(j) == 2 ** (j - 3) for j in range(3, s + 3))
        assert sum(valuations) == (s + 1) * n - 1


def verify_marks():
    for p, k in ((3, 2), (3, 3), (5, 2), (7, 2)):
        vectors = tuple(product(range(p), repeat=k))
        kernel_counts = {}
        for z in vectors:
            if not any(z):
                continue
            values = [sum(a * b for a, b in zip(z, x)) % p for x in vectors]
            kernel = tuple(i for i, value in enumerate(values) if value == 0)
            assert len(kernel) == p ** (k - 1)
            assert len(set(values)) == p
            kernel_counts[kernel] = kernel_counts.get(kernel, 0) + 1
        assert len(kernel_counts) == (p**k - 1) // (p - 1)
        assert set(kernel_counts.values()) == {p - 1}
        assert sum(kernel_counts.values()) == p**k - 1


def verify_augmentation_slopes():
    # Gram matrix for e_i - e_t, computed from their actual point coordinates.
    for t in range(2, 14):
        basis = [[int(i == j) - int(j == t - 1) for j in range(t)] for i in range(t - 1)]
        gram = [[Fraction(sum(a * b for a, b in zip(u, v))) for u in basis] for v in basis]
        determinant = Fraction(1)
        for i in range(t - 1):
            pivot = gram[i][i]
            determinant *= pivot
            for j in range(i + 1, t - 1):
                factor = gram[j][i] / pivot
                gram[j] = [u - factor * v for u, v in zip(gram[j], gram[i])]
        assert determinant == t


def divisors_prime(value):
    prime = 2
    while prime <= isqrt(value):
        if value % prime == 0:
            exponent = 0
            while value % prime == 0:
                value //= prime
                exponent += 1
            yield prime, exponent
        prime += 1
    if value > 1:
        yield value, 1


def verify_bad_prime_count():
    # For each g and exponent i there can be at most three offending primes.
    for g in range(12, 44):
        for i in range(1, 6):
            value = g**i
            bad = [p for p, v in divisors_prime(value - 1) if p ** (4 * v) > value]
            assert len(bad) <= 3
    # The 2i bound for roots of unity also covers noncyclic dyadic unit groups.
    for p in (2, 3, 5, 7):
        for w in (1, 2, 3):
            modulus = p**w
            for i in range(1, 16):
                roots = [x for x in range(modulus) if gcd(x, p) == 1 and pow(x, i, modulus) == 1]
                assert len(roots) <= 2 * i


if __name__ == "__main__":
    verify_even_conductors()
    verify_marks()
    verify_bad_prime_count()
    verify_augmentation_slopes()
    print("Conductors, marking counts, prime avoidance, and augmentation Gram checks passed.")
