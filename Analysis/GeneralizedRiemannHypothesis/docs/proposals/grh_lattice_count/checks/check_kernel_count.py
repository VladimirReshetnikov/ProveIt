#!/usr/bin/env python3
"""Exact small-index lattice and row counts, with no external dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def factorizations(n, rank):
    """Ordered positive factors whose product is n, including rank zero."""
    if rank == 0:
        if n == 1:
            yield ()
        return
    for d in range(1, n + 1):
        if n % d == 0:
            for rest in factorizations(n // d, rank - 1):
                yield (d,) + rest


def hermite_forms(n, rank):
    """Column Hermite normal forms of all index n sublattices of Z^rank."""
    for diag in factorizations(n, rank):
        pairs = [(i, j) for i in range(rank) for j in range(i + 1, rank)]
        for vals in product(*(range(diag[i]) for i, _ in pairs)):
            mat = [[int(i == j) * diag[i] for j in range(rank)]
                   for i in range(rank)]
            for (i, j), v in zip(pairs, vals):
                mat[i][j] = v
            yield tuple(zip(*mat))  # columns


def counts(n, rank):
    return sum(prod(d ** (rank - 1 - i) for i, d in enumerate(diag))
               for diag in factorizations(n, rank))


def row_kills(row, cols, modulus):
    return all(sum(x * y for x, y in zip(row, col)) % modulus == 0
               for col in cols)


def main():
    spectra = convolutions = primitive_checks = tested_lattices = 0
    individual_checks = 0
    strict = False
    for m in range(2, 8):
        for rank in range(4):
            rows = list(product(range(m), repeat=rank))
            order = lambda row: m // gcd(m, *row)
            images = Counter(map(order, rows))
            a = rank + 2
            moment = sum(Fraction(mult, h**a) for h, mult in images.items())
            assert moment <= sum(Fraction(1, h**(a-rank))
                                 for h in range(1, m+1) if m % h == 0)
            primes = [p for p in range(2, m+1) if m % p == 0 and
                      all(p % d for d in range(2, p))]
            if prod(primes) == m:
                assert moment == prod(1 + Fraction(p**rank-1, p**a)
                                      for p in primes)
            if rank:
                assert all(order(row) == m for row in rows if gcd(m, *row) == 1)
            spectra += 1
            for n in range(1, 11):
                lattices = list(hermite_forms(n, rank))
                assert len(lattices) == counts(n, rank)
                total = primitive_total = 0
                per_primitive = {row: 0 for row in rows if order(row) == m}
                for cols in lattices:
                    killed = [row for row in rows if row_kills(row, cols, m)]
                    assert len(killed) <= n
                    strict |= 0 < len(killed) < n
                    total += len(killed)
                    for row in killed:
                        if row in per_primitive:
                            per_primitive[row] += 1
                            primitive_total += 1
                predicted = sum(mult*counts(n//h, rank)
                                for h, mult in images.items() if n % h == 0)
                assert total == predicted
                assert primitive_total == (images[m]*counts(n//m, rank)
                                            if n % m == 0 else 0)
                per_kernel = counts(n//m, rank) if n % m == 0 else 0
                assert all(count == per_kernel for count in per_primitive.values())
                individual_checks += len(per_primitive)
                tested_lattices += len(lattices)
                convolutions += 1
                primitive_checks += 1
    assert strict
    print(f"{individual_checks} individual surjective-row / index checks passed.")
    print(f"{spectra} finite row distributions, {convolutions} convolution identities,")
    print(f"{primitive_checks} full-rank primitive-row identities, and")
    print(f"{tested_lattices} Hermite-form annihilator bounds passed.")


if __name__ == "__main__":
    main()
