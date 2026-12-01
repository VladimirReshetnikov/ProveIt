#!/usr/bin/env python3
"""Compare exact circle-group counts with Euler products for three finite lists."""
import argparse
import math


def smallest_prime_factors(limit):
    table = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if table[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if table[multiple] == multiple:
                    table[multiple] = p
    return table


def distinct_factors(n, table):
    factors = []
    while n > 1:
        p = table[n]
        factors.append(p)
        while n % p == 0:
            n //= p
    return factors


def multiply(z, w, p):
    x, y = z
    u, v = w
    return ((x * u - y * v) % p, (x * v + y * u) % p)


def power(z, n, p):
    ans = (1, 0)
    while n:
        if n % 2:
            ans = multiply(ans, z, p)
        z = multiply(z, z, p)
        n //= 2
    return ans


def primitive(z, n, factors, p):
    assert power(z, n, p) == (1, 0)
    return all(power(z, n // q, p) != (1, 0) for q in factors)


def reduce_point(a, b, d, p):
    den = pow(d, -1, p)
    return (a * den % p, b * den % p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=100_000)
    parser.add_argument('--product-cutoff', type=int, default=1_000_000)
    args = parser.parse_args()
    if args.bound < 13 or args.product_cutoff < 13:
        parser.error('Both limits must be at least 13.')
    spf = smallest_prime_factors(max(args.bound + 1, args.product_cutoff))
    products = [1 / 8, 1 / 16]
    for q in range(3, args.product_cutoff + 1):
        if spf[q] == q and q not in (5, 13):
            h_pair = (1 - 1/q)**2
            h_triple = (1 - 1/q) * (1 - 2/q)
            products[0] *= 1 - (1 - h_pair)/(q - 1)
            products[1] *= 1 - (1 - h_triple)/(q - 1)
    counts = {1:[0, 0, 0], -1:[0, 0, 0]}
    total = 0
    for p in range(2, args.bound + 1):
        if spf[p] != p:
            continue
        total += 1
        if p in (2, 5, 13):
            continue
        sign = 1 if p % 4 == 1 else -1
        group_order = p - sign
        factors = distinct_factors(group_order, spf)
        a = reduce_point(3, 4, 5, p)
        b = reduce_point(5, 12, 13, p)
        if primitive(a, group_order, factors, p) and primitive(b, group_order, factors, p):
            counts[sign][0] += 1
            ab = multiply(a, b, p)
            counts[sign][1] += primitive(multiply((0, 1), ab, p), group_order, factors, p)
            counts[sign][2] += primitive(ab, group_order, factors, p)
    assert counts[1][2] == counts[-1][2] == 0
    print(f'p <= {args.bound}; total primes = {total}; Euler cutoff = {args.product_cutoff}')
    for sign, values in counts.items():
        for label, count in zip(('A,B', 'A,B,iAB', 'A,B,AB'), values):
            print(f'sign {sign:+d} | {label:8} | {count:7} | observed among all primes {count/total:.7f}')
    for label, value, tail in zip(('A,B', 'A,B,iAB'), products, (2, 3)):
        # 1 - product(1-t_k) <= sum t_k, and sum_{k>L} 1/(k(k-1))=1/L.
        print(f'{label:8} | predicted per sign {value:.9f} | truncation error <= {value*tail/args.product_cutoff:.2g}')


if __name__ == '__main__':
    main()
