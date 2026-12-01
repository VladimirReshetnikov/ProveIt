"""Exact examples for sharp Selmer minors and the strict torsion cutoff."""
from itertools import combinations, product


def three_valuation(n):
    if n == 0:
        return float("inf")
    exponent = 0
    while n % 3 == 0:
        n //= 3
        exponent += 1
    return exponent


def check_matrix(rows, depth):
    modulus = 3**depth
    vectors = product(range(modulus), repeat=2)
    size = sum(all((a*x+b*y) % modulus == 0 for a, b in rows) for x, y in vectors)
    augmented = rows + [(modulus, 0), (0, modulus)]
    determinants = [a*d-b*c for (a,b),(c,d) in combinations(augmented, 2)]
    minimum = min(map(three_valuation, determinants))
    assert size == 3**minimum


for depth in (1, 2):
    for a,b,c,d in product(range(4), repeat=4):
        check_matrix([(a,b),(c,d)], depth)
    for x in (0, 1, 3, 9, 27):
        size = sum(x*t % (3**depth) == 0 for t in range(3**depth))
        assert size == 3**min(three_valuation(x), depth)
    for exponent in range(1, 7):
        size = sum(3**depth*t % 3**exponent == 0 for t in range(3**exponent))
        if size < 3**depth:
            assert size == 3**exponent
        if exponent > depth:
            assert size == 3**depth < 3**exponent
print("512 exact two-column matrices, 10 scalar reductions and 12 torsion cutoffs passed.")
