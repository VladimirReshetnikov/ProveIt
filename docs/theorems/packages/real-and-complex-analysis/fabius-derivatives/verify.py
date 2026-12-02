#!/usr/bin/env python3
"""Exact rational checks of critical wall heights for the Fabius CDF.

Run with Python 3.9+ using only its standard library. The final two
columns are floating-point displays. All wall heights used in the third
column are evaluated as exact rational numbers first.
"""
import argparse
from fractions import Fraction
from math import comb, e, exp, expm1, factorial, lcm, log, pi, sqrt


def moments(order):
    """Return E[X^k] for 0 <= k <= order for X=(U+X')/2."""
    values = [Fraction(1)]
    for k in range(1, order + 1):
        numerator = sum(comb(k, i) * values[i] / (k - i + 1) for i in range(k))
        values.append(numerator / (2**k - 1))
    return values


def thue_morse(k):
    return (-1) ** bin(k).count("1")


def wall_height(n, u, values):
    """Return 2^(n(n+1)/2) F(u / 2^n) for an integer 0 <= u <= 2^n."""
    if not 0 <= u <= 2**n:
        raise ValueError("wall outside the unit interval")
    denominator = lcm(*(value.denominator for value in values[:n + 1]))
    coefficients = [(-1)**j * comb(n, j) * int(denominator * values[j])
                    for j in range(n + 1)]

    def tail_moment(v):
        total = 0
        for coefficient in coefficients:
            total = total * v + coefficient
        return total

    numerator = sum(thue_morse(k) * tail_moment(u - k) for k in range(u))
    return Fraction(2**n * numerator, factorial(n) * denominator)


def limiting_constant():
    """Double-precision C = E[exp(-sX)] times product_j (1-exp(-s 2^j))."""
    s = 2 * e
    value = 1.0
    for j in range(1, 61):
        v = s * 2**(-j)
        value *= -expm1(-v) / v
    for j in range(8):
        value *= -expm1(-s * 2**j)
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", metavar="n", type=int, nargs="*",
                        default=[24, 48, 72, 96, 120, 144],
                        help="orders for the height table (at least 8)")
    orders = parser.parse_args().orders
    if min(orders) < 8:
        parser.error("table orders must be at least 8")
    values = moments(max(20, max(orders)))
    assert wall_height(1, 1, values) / 2 == Fraction(1, 2)
    assert wall_height(2, 1, values) / 8 == Fraction(5, 72)
    for n in range(1, 7):
        for u in range(1, 2**n):
            complement = wall_height(n, 2**n - u, values)
            assert wall_height(n, u, values) + complement == 2**(n*(n+1)//2)

    constant = limiting_constant()
    print("Exact small-grid checks passed.")
    # Exact input bounds from the atanh series for log(2), and the factorial
    # series for e. All omitted terms are bounded by a geometric series.
    terms = 20
    log_lower = 2 * sum(Fraction(1, (2*j + 1) * 3**(2*j + 1))
                        for j in range(terms))
    log_upper = log_lower + Fraction(9, 4 * (2*terms + 1) * 3**(2*terms + 1))
    e_lower = sum(Fraction(1, factorial(j)) for j in range(terms))
    e_upper = e_lower + Fraction(terms + 1, terms * factorial(terms))
    assert Fraction(66845, 2**20) < log_lower / (4 * e_upper)
    assert log_upper / (4 * e_lower) < Fraction(66846, 2**20)
    scale = 2**210
    lower = wall_height(20, 66845, values) / scale
    upper = wall_height(20, 66846, values) / scale
    assert Fraction(780747, 10**10) < lower < upper < Fraction(780821, 10**10)
    print("Certified: 0.0000780747 < F(log(2)/(4e)) < 0.0000780821")
    print(f"C = {constant:.12f}")
    print("    n    u       exact height       asymptotic     exact/asymptotic")
    for n in orders:
        center = (n + log(n) / 2) / (2 * e)
        u = max(2, 4 * round((center - 2) / 4) + 2)
        j = u // 2
        assert thue_morse(j) == -thue_morse(j - 1)
        height = wall_height(n, u, values)
        asymptotic = constant * exp(2*e*(u - center)) / sqrt(2*pi)
        print(f"{n:5d} {u:4d} {float(height):18.10g} {asymptotic:16.10g}"
              f" {float(height) / asymptotic:18.8f}")


if __name__ == "__main__":
    main()
