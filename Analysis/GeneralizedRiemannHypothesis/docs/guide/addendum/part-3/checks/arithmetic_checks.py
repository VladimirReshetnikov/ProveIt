#!/usr/bin/env python3
"""Exact checks of the J jet orders and the local integral source formulas."""
from fractions import Fraction
from itertools import combinations, product


def row_test(k, c, gap, m):
    initial = [6 * (k - i) - 7 for i in range(k)]
    words = [Fraction(a) + Fraction(k + 1, 2) - i
             for i, a in enumerate(initial, start=1)]
    original, adjusted = initial[:], initial[:]
    for j in range(1, m + 1):
        r, s = len(original), len(original) + c
        node = 1000 + j * gap
        eta = node - (k + (2 * j - 1) * c) // 2
        entries = words[:]
        for t in range(1, j):
            entries += [-(1000 + t * gap) + Fraction(c + 1 - 2 * i, 2)
                        for i in range(1, c + 1)]
        numerical = [a + node - Fraction(r + s + 1 - 2 * i, 2)
                     for i, a in enumerate(entries, start=1)]
        local = [a + node for a in original]
        assert numerical == [a + eta for a in adjusted]
        assert sum(local) - sum(numerical) == r * s // 2
        true_power = original[-1] + node
        printed_power = -original[-1] - node - c // 2
        assert true_power >= 0 and printed_power < 0
        adjusted.extend([-eta] * c)
        original.extend([-node] * c)


def valuation(x, p):
    def order(n):
        n = abs(n)
        if n == 0:
            raise ValueError("valuation of zero")
        out = 0
        while n % p == 0:
            out += 1
            n //= p
        return out

    return order(x.numerator) - order(x.denominator)


def check_rectangular(p, integral, power):
    # The integral source is the kernel of the indicated congruences.
    q = p ** power
    count = sum(all(sum(a * b for a, b in zip(row, x)) % q == 0
                    for row in integral)
                for x in product(range(q), repeat=len(integral[0])))
    residue_size = q ** len(integral[0])
    assert residue_size % count == 0
    index = residue_size // count
    # Compute the same index using the minors of [I | A] over Q.
    cols = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    cols += [(Fraction(a, q), Fraction(b, q)) for a, b in zip(*integral)]
    minors = [a * d - b * c for (a, b), (c, d) in combinations(cols, 2)]
    length = -min(valuation(m, p) for m in minors if m)
    assert index == p ** length
    return length


if __name__ == "__main__":
    n = 0
    for k, c, gap, m in product((2, 4, 8), (2, 4, 6), (10, 28), (2, 6)):
        row_test(k, c, gap, m)
        n += m
    print(f"Degree identities and sign checks passed for {n} arrows.")
    assert check_rectangular(3, [[1, 2, 0], [2, 4, 9]], 2) == 2
    assert check_rectangular(3, [[3, 3, 0], [0, 3, 3]], 2) == 2
    assert check_rectangular(2, [[1, 0, 2], [1, 2, 0]], 2) == 3
    assert check_rectangular(2, [[0, 0, 0], [0, 0, 0]], 2) == 0
    deficits = [max(2 - b, 0) for b in (-1, 2, 4)]
    assert sum(deficits) == 3 and 4 * max(deficits) == 12
    print("Exact kernel counts and maximal minors agree in four local examples.")
    print("The rank-four example costs 3 local index steps; scalar clearing costs 12.")
