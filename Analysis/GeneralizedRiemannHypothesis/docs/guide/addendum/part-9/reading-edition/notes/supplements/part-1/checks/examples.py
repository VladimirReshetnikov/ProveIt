#!/usr/bin/env python3
"""Finite consistency checks for the addendum. Run with Python 3.8 or newer.

Arithmetic, polynomial, and lattice checks use exact integers or fractions.
The last check evaluates the zeta observable in ordinary floating point at
a finite set of arguments. These checks do not prove an infinite statement.
"""

from fractions import Fraction
from math import comb, fsum, gcd, isqrt, log, pi, sqrt


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def valuation(value, prime):
    if value == 0:
        raise ValueError("valuation needs a nonzero integer")
    exponent = 0
    while value % prime == 0:
        exponent += 1
        value //= prime
    return exponent


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_arithmetic():
    odd_primes = [n for n in range(3, 50) if is_prime(n)]
    for p in odd_primes:
        for i in range(1, 37):
            exponent = valuation(p ** (2 * i) - 1, 2)
            check(exponent == valuation(p - 1, 2) + valuation(p + 1, 2)
                  + valuation(i, 2), ("2-adic exponent", p, i))
            check(2 ** exponent <= 2 * (p + 1) * i, ("size bound", p, i))
    for i in range(1, 55):
        check(valuation(4 ** i - 1, 3) == 1 + valuation(i, 3),
              ("3-adic exponent", i))
    for tower_size in (1, 3, 9, 27):
        check(all(pow(4, i, 3 * tower_size) != 1
                  for i in range(1, tower_size)), ("order", tower_size))

    modulus = 18480
    primes = [modulus * h + modulus // 2 - 1 for h in range(40)]
    primes = [d for d in primes if is_prime(d)]
    check(primes, "expected examples in the specified progression")
    for d in primes:
        check(d % 8 == 7 and 2 * (d + 1) % modulus == 0
              and (d + 1) % modulus != 0, ("progression", d))
        for p in (2, 3, 5, 7, 11):
            check(pow(p, (d - 1) // 2, d) == 1, ("splitting", d, p))

    print("Arithmetic: 2-adic and 3-adic order identities;",
          len(primes), "auxiliary primes with splitting at 2, 3, 5, 7, 11.")


def check_root_specialization():
    # Substitute X = T-1 in (1+X)^N-1 and reduce modulo T^N-1.
    # This evaluates at every root of unity of order dividing N exactly.
    for ell in (2, 3, 5):
        for h in range(1, 4):
            n = ell ** h
            coefficients = [0] + [comb(n, j) for j in range(1, n + 1)]
            check(sum(c * (-1) ** j for j, c in enumerate(coefficients)) == -1,
                  ("unit reference value", ell, h))
            remainder = [0] * n
            for j, c in enumerate(coefficients):
                for degree in range(j + 1):
                    remainder[degree % n] += c * comb(j, degree) * (-1) ** (j - degree)
            check(all(value == 0 for value in remainder),
                  ("root-of-unity evaluations", ell, h))
    print("Specialization: unit reference values and vanishing at all candidate orders.")


def check_projection_defect():
    ell = 5
    a = 2
    lengths = []
    for h in range(1, 8):
        modulus = ell ** h
        determinant = 1 + a * a
        check(determinant % modulus == 0, ("lift", a, h))
        matrix = ((a * a, -a), (-a, 1))
        good = (1, a)
        bad = (-a, 1)

        def apply(vector):
            return tuple(sum(x * y for x, y in zip(row, vector)) for row in matrix)

        check(apply(good) == (0, 0), "good eigenvector")
        check(apply(bad) == tuple(determinant * x for x in bad), "bad eigenvector")
        coefficients = (Fraction(1, determinant), Fraction(a, determinant))
        projection_length = max(valuation(c.denominator, ell) for c in coefficients)
        minors_gcd = gcd(gcd(matrix[0][0], matrix[0][1]), matrix[1][1])
        minor_length = valuation(determinant, ell) - valuation(minors_gcd, ell)
        check(projection_length == minor_length and minor_length >= h,
              ("defect", h, a, projection_length, minor_length))
        lengths.append(projection_length)

        # One digit of Hensel lifting, retaining the same root modulo ell^h.
        digit = (-(determinant // modulus) * pow(2 * a, -1, ell)) % ell
        a += digit * modulus
    print("Projection defect at 5: lengths for h = 1,...,7:", lengths)


def check_zeta_observable():
    gamma = 0.5772156649015328606
    constant = 2 + gamma - log(4 * pi)
    check(abs(constant - 0.046191417932242) < 1e-13, "zero-sum constant")
    check(abs(1 + gamma - (constant + log(2 * pi) - (1 - log(2)))) < 1e-14,
          "endpoint identity")
    arguments = (1, 1.25, 2, 3, 4.5, 8, 17, 81, 125, 256, 625, 1024)
    powers = []
    for p in range(2, max(arguments) + 1):
        if is_prime(p):
            n = p
            while n <= max(arguments):
                powers.append((n, log(p)))
                n *= p

    maximum_ratio = 0.0
    for x in arguments:
        prime_sum = fsum(weight * (x / n - 1) for n, weight in powers if n <= x)
        observable = fsum((prime_sum, -x * log(x), (1 + gamma) * x))
        if x == 1:
            tail = 1 - log(2)
        else:
            # At x >= 1.25 the geometric remainder after 256 terms is < 1e-47.
            tail = fsum(x ** (-2.0 * k) / (2 * k * (2 * k + 1))
                        for k in range(1, 257))
        ratio = abs(observable - log(2 * pi) + tail) / sqrt(x)
        check(ratio <= constant + 1e-10, ("zeta observable", x, ratio, constant))
        maximum_ratio = max(maximum_ratio, ratio)
    print(f"Zeta observable: {len(arguments)} points; maximum |remainder|/sqrt(x)"
          f" = {maximum_ratio:.10f}, theoretical envelope = {constant:.10f}.")


def main():
    check_arithmetic()
    check_root_specialization()
    check_projection_defect()
    check_zeta_observable()


if __name__ == "__main__":
    main()
