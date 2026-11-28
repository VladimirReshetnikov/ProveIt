"""Evaluate labels at the identity by counting subspaces; compare exact product and floor."""
from functools import cache
from fractions import Fraction
from math import prod


@cache
def grassmann(q, n, k):
    if k == 0 or k == n:
        return 1
    return grassmann(q, n-1, k-1) + q**k * grassmann(q, n-1, k)


def partitions(n, maximum):
    if n == 0:
        yield ()
        return
    for d in range(1, min(n, maximum)+1):
        for tail in partitions(n-d, d):
            yield (d, *tail)


def main():
    examples = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 16, 25):
        def A(r):
            return prod(q**j-1 for j in range(1, r+1))

        for n in range(17):
            order_gl = prod(q**n-q**j for j in range(n))
            for degrees in partitions(n, n):
                rank = 0
                dimension = 1
                for d in degrees:
                    rank += d
                    dimension *= grassmann(q, rank, d) * A(d-1)
                denominator = prod(q**d-1 for d in degrees)
                assert denominator * dimension == A(n)
                assert Fraction(dimension**2, order_gl) >= (1-Fraction(n, q))/q**n
                examples += 1
    print(f"{examples:,} combinations of field size and factor degrees, ranks 0 through 16.")
    print("The test checks the numerical identities even for degree lists unavailable as squarefree labels.")
    print("q=3, factor degrees 1 and 2: 13 planes times a degree-2 character gives dimension 26.")


if __name__ == "__main__":
    main()
