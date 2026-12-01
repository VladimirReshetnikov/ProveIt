#!/usr/bin/env python3
"""Count ranks in U(n+2)=U(n+1)-2U(n), with x^3-2 splitting types."""
import argparse
from collections import Counter
from math import isqrt


def sieve(limit):
    table = bytearray(b"\x01") * (limit + 1)
    table[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p * p::p] = b"\x00" * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if table[p]]


def lucas(n, p):
    # In F_p[X]/(X^2-X+2), the coefficient of X in X^n is U_n.
    def mul(left, right):
        a, b = left
        c, d = right
        return ((a*c - 2*b*d) % p, (a*d + b*c + b*d) % p)

    power, product = (0, 1), (1, 0)
    while n:
        if n & 1:
            product = mul(product, power)
        power = mul(power, power)
        n //= 2
    return product[1]


def prime_factors(n, primes):
    for q in primes:
        if q*q > n:
            break
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
    if n > 1:
        yield n


def rank(p, primes):
    sign = 1 if p % 7 in (1, 2, 4) else -1
    group_order = p - sign
    result = group_order
    for q in prime_factors(group_order, primes):
        while result % q == 0 and lucas(result // q, p) == 0:
            result //= q
    return result, group_order


def splitting_type(p):
    if p % 3 == 2:
        return "1+2"
    return "1+1+1" if pow(2, (p-1)//3, p) == 1 else "3"


def direct_check(p, reported_rank, reported_type):
    a, b = 0, 1
    for n in range(1, p+2):
        a, b = b, (b-2*a) % p
        if a == 0:
            if n != reported_rank:
                raise AssertionError((p, n, reported_rank))
            break
    else:
        raise AssertionError(("rank absent", p))
    roots = sum(pow(z, 3, p) == 2 % p for z in range(p))
    if {0: "3", 1: "1+2", 3: "1+1+1"}[roots] != reported_type:
        raise AssertionError(("incorrect splitting type", p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1000000)
    args = parser.parse_args()
    if args.limit < 11:
        parser.error("--limit must be at least 11")
    primes = sieve(args.limit)
    cases, selected = Counter(), Counter()
    for p in primes:
        if p in (2, 3, 7):
            continue
        r, order = rank(p, primes)
        cycle = splitting_type(p)
        if p < 1000:
            direct_check(p, r, cycle)
        cases[cycle] += 1
        selected[cycle] += int(r == order)
    print(f"Prime cutoff: {args.limit}")
    print("Omit 2, 3, 7. Direct recurrence and root-count cross-check for p < 1000.")
    print("Cycle type     All    Maximal    Fraction within type")
    for cycle in ["1+1+1", "1+2", "3"]:
        print(f"{cycle:9} {cases[cycle]:7} {selected[cycle]:9} "
              f"{selected[cycle] / cases[cycle]:20.6f}" if cases[cycle]
              else f"{cycle:9}       0         0                    -")
    total = sum(cases.values())
    maximal = sum(selected.values())
    print(f"{'All':9} {total:7} {maximal:9} {maximal/total:20.6f}")


if __name__ == "__main__":
    main()
