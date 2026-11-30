"""Exact size bounds for the auxiliary prime and its twist-box margin.

For Q a multiple of 18480, 1/2 < beta < 1, H >= 0, return integers E, M
such that the paper argument finds d <= 2**E and proves |T_0| >= 2**(-M).
The routine computes the *exponents* and never enumerates primes up to 2**E.
"""
from argparse import ArgumentParser
from fractions import Fraction as F


def ceil(x):
    return -(-x.numerator // x.denominator)


def ceil_log2(x):
    """Positive rational x >= 1."""
    if x < 1:
        raise ValueError("ceil_log2 requires x >= 1")
    a, b = x.numerator, x.denominator
    bits = a.bit_length() - b.bit_length()
    return bits + int(a > (b << bits))


def totient(n):
    remaining = value = n
    p = 2
    while p * p <= remaining:
        if remaining % p == 0:
            value -= value // p
            while remaining % p == 0:
                remaining //= p
        p += 1
    if remaining > 1:
        value -= value // remaining
    return value


def budget(Q, beta, H):
    beta, H = F(beta), F(H)
    if Q <= 0 or Q % 18480 or not F(1, 2) < beta < 1 or H < 0:
        raise ValueError("Expected 18480 | Q, Q > 0, 1/2 < beta < 1 and H >= 0")
    eta, h = beta - F(1, 2), totient(Q)
    lam = eta / 9
    v = max(2, 2 + ceil(H))
    # g_* = 2**(-g_bits) is no larger than the bound in the paper.
    g_bits = 4 + ceil_log2(v) + 2 * (v + v * v)
    shell_cutoff = ceil((1 + ceil_log2(432 / eta) + 2 * g_bits) / lam)
    moment = 16 * (1 + 1 / (2 * lam))**3 + 2 * (1 + 2 / lam)**3
    total_moment = 2 * h * (moment + 1) / lam
    excluded_weight = ((1 << shell_cutoff) * shell_cutoff +
                       704 * total_moment * Q**2 / lam**2)
    L = 8 * (Q + 1)
    inverse_alpha = 2048 * Q**4
    inverse_collar_radius = 64 * L * inverse_alpha
    log_derivative_bound = 8 * L * inverse_alpha
    k = 2 + inverse_collar_radius + ceil(h * (log_derivative_bound + excluded_weight + 6))
    prime_exponent = 16 * k**3
    log_q = ceil_log2(Q)
    log_T = log_q + (prime_exponent + 1) // 2
    product_exponent = h * (2 * g_bits + log_T + 5 + 2 * (log_q + prime_exponent))
    return shell_cutoff, k, prime_exponent, product_exponent


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=int, default=18480)
    parser.add_argument("--beta", type=F, default=F(3, 4))
    parser.add_argument("--height", type=F, default=F(4))
    args = parser.parse_args()
    cutoff, k, E, M = budget(args.level, args.beta, args.height)
    print("Largest initially excluded shell:", cutoff)
    print("Bit length of k:", k.bit_length())
    print("Bit length of E in d <= 2^E:", E.bit_length())
    print("Bit length of M in |T_0| >= 2^(-M):", M.bit_length())
