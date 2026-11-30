"""Finite exact examples for the Theorem C compression correction. Python 3."""

from fractions import Fraction
from itertools import product
from math import prod


def square_smallroot_checks():
    """Verify the inequalities in a small range and the endpoint factor."""
    cases = 0
    for q, r, planes in product((2, 3, 5, 7), range(1, 7), range(1, 4)):
        current_rank = r + 2 * planes
        for target_rank in range(r + current_rank + 4, r + current_rank + 10):
            difference = target_rank - current_rank
            # Compare squared moduli, to keep odd powers of sqrt(q) exact.
            root_squared = Fraction(1, q ** (2 * target_rank - r - 2))
            assert q ** (2 * difference + current_rank) * root_squared <= 1
            assert q ** (2 * (current_rank + 1) + difference) * root_squared <= 1
            maximum_root = Fraction(1, q ** (current_rank + 1))
            weights = prod(1 + q ** i * maximum_root for i in range(current_rank))
            assert weights - 1 < 1
            cases += 1
    return cases


def quadratic_mul(x, y):
    """Represent a + b sqrt(2) by (a,b)."""
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def conjugation_check():
    # a^2 = sqrt(2). The ordinary compression of diag(1,0) onto (1,a)
    # is 1/(1+sqrt(2)); its embedding with sqrt(2) -> -sqrt(2)
    # has absolute value 1 + sqrt(2).
    assert quadratic_mul((1, 1), (-1, 1)) == (1, 0)
    assert quadratic_mul((1, -1), (-1, -1)) == (1, 0)
    # The norm of the transformed rank-one projector is
    # (1+sqrt(2))/(sqrt(2)-1) = 3+2 sqrt(2).
    assert quadratic_mul((-1, 1), (3, 2)) == (1, 1)


def finite_clearing_example():
    # P is projection onto (1,2); at 5 its first column is (1,2)/5.
    # Lambda acts as 5 on that line, whereas compression of diag(1,0)
    # acts as 1/5. The bound on the sole eigenvalue is sharp.
    projected_first_column = (Fraction(1, 5), Fraction(2, 5))
    assert tuple(5 * x for x in projected_first_column) == (1, 2)
    delta = projected_first_column[0]
    assert 5 * delta == 1


if __name__ == "__main__":
    conjugation_check()
    finite_clearing_example()
    total = square_smallroot_checks()
    print("Exact compression and clearing identities passed.")
    print(f"Both transfer-radius conditions and Hecke contraction passed in {total} cases.")
