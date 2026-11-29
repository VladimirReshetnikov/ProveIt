#!/usr/bin/env python3
"""Finite checks of the Fejér majorant and the Jacobi block inequality."""
from math import fsum, gcd, isqrt, lcm, log, pi, sin


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def jacobi(a, n):
    """Jacobi symbol for positive odd n, including n=1."""
    s = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        if (a % 4, n % 4) == (3, 3):
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0


def check_weights():
    cases = residues = 0
    max_error = 0.0
    for dmax in range(1, 9):
        for length in (1, 3, 11):
            h = max(length, dmax)
            modes = lcm(*range(1, dmax + 1))
            modulus = 16 * h * modes
            a = 7
            mass = []
            for v in range(modulus):
                # Use a symmetric representative for stable geometric summation.
                z = (v - a + modulus // 2) % modulus - modulus // 2
                size = modes if z == 0 else sin(pi * modes * z / modulus) / sin(pi * z / modulus)
                mass.append(size ** 2 / (modulus * modes))
            assert min(mass[a:a + length]) >= 1 / (64 * h)
            for d in range(1, dmax + 1):
                assert modulus % d == 0 and modulus // d >= modes
                for b in range(d):
                    error = abs(fsum(mass[b::d]) - 1 / d)
                    assert error < 1e-12
                    max_error = max(error, max_error)
                    residues += 1
            cases += 1
    return cases, residues, max_error


def check_pairs():
    pairs = 0
    for n in range(1, 51):
        for m in range(1, 51):
            d = odd_part(n * m)
            total = sum(jacobi(-v, odd_part(n)) * jacobi(-v, odd_part(m)) for v in range(d))
            exact = sum(gcd(x, d) == 1 for x in range(d)) if isqrt(d) ** 2 == d else 0
            assert total == exact
            pairs += 1
    return pairs


def check_block():
    cases = 0
    for k in (1, 2, 3, 4, 8, 16):
        for x in (1, 5, 20, 100):
            for start in (-19, 0, 7):
                h = max(x, 4 * k ** 2)
                for coeff in (lambda n: 1, lambda n: (1j) ** (n * (n + 1) // 2)):
                    data = [sum(coeff(n) * jacobi(-v, odd_part(n)) for n in range(k, 2 * k))
                            for v in range(start, start + x)]
                    val = sum(abs(z) ** 2 for z in data)
                    assert val <= 64 * h * 8 * k * (1 + log(2 * k))
                    cases += 1
    return cases


if __name__ == "__main__":
    count, classes, error = check_weights()
    print(f"Probability kernels: {count}; residue masses: {classes}; max absolute error: {error:.3g}")
    print(f"Jacobi pair correlations checked exactly: {check_pairs()}")
    print(f"Sample block inequalities checked: {check_block()}")
