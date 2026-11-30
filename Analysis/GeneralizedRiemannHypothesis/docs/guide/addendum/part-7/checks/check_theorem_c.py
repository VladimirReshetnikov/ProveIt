"""Exact arithmetic checks for the critical characters and large inert primes.

This script tests finite specializations of the formulas in the repair. The
automorphic and formal-group theorems are mathematical inputs to those formulas.
"""
from fractions import Fraction


def val_factorial(n, p):
    value = 0
    while n:
        n //= p
        value += n
    return value


def val_product_of_consecutive(d, length, p):
    return val_factorial(d + length, p) - val_factorial(d, p)


def exchange_counts():
    # The arithmetic dependencies used in the table, independent of other data.
    # The odd target rank here is a power of 3 and k = r + 1 - m.
    m, r = 10_000, 3**13
    k, t = r + 1 - m, 5 * r
    assert k >= 100 * m and k % 2 == m % 2 == 0
    first = (7 * m + k) // 2
    for j in (1, m // 2, m):
        shift = j + (t - 11 * m - 1) // 2
        assert shift > 0 and shift <= t - r
        assert 2 * (first - 7 * m // 2) == k
        assert 7 * m // 2 + m + m // 2 == 5 * m
    print(f"Three-list check: m={m}, k={k}, sharp={k//2}, other={5*m}.")


def factorial_bounds():
    checks = 0
    for p in (3, 5, 7, 11, 13, 17):
        for length in range(1, 9):
            for degree in range(0, 91):
                d = max(degree - length, 0)
                i = d // p
                if i > length:
                    continue
                loss = val_product_of_consecutive(d, length, p)
                for source_weight in {d, degree}:
                    for partner_weight in (0, 1, 4, 10):
                        for partner_degree in (partner_weight, partner_weight + length):
                            j = min(i, partner_degree)
                            first_div = max(Fraction(source_weight, p) - partner_weight, 0)
                            assert val_factorial(degree, p) - j <= first_div + 2 * loss
                            checks += 1
    print(f"Factorial comparison C1 passed {checks} local integer cases.")


def counterexample():
    # A small illustration of the local mechanism, with an actual inert prime
    # for Q(sqrt(-7)). The general admissible-family obstruction is in the text.
    p, kappa, degree, length = 13, 8, 10, 4
    assert pow(p, 3, 7) == 6
    d = max(degree - length, 0)
    loss = val_product_of_consecutive(d, length, p)
    j = min(d // p, degree)
    missed = min(Fraction(kappa, p), kappa)
    assert loss == j == val_factorial(degree, p) == 0
    assert missed > 0
    print(f"At inert p={p}, first missed minimum={missed}; loss and factorial valuation are both zero.")


if __name__ == "__main__":
    exchange_counts()
    factorial_bounds()
    counterexample()
