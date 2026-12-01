#!/usr/bin/env python3
"""Verify the sharp marginal symmetry floor by independent Young branching.

No external dependencies. From the article, the predicted lowest spectral
value is a binomial expression. The independent computation branches every
partition to the one-row shape (k), counting standard skew tableaux, then
divides by the number of ordinary standard tableaux. This is the eigenvalue
of the average of all k-subset symmetrizers. At 2 <= k <= ceil(n/d) the
unique minimizing partition should have row lengths differing by at most one
(zero rows count). Exhaustion over finite ranges supplements the general proof.
"""

from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction
from math import comb


def partitions(total, max_rows, max_part=None):
    """Generate partitions of total with at most max_rows positive parts."""
    if total == 0:
        yield ()
        return
    if max_rows == 0:
        return
    limit = total if max_part is None else min(max_part, total)
    for first in range(limit, 0, -1):
        for rest in partitions(total - first, max_rows - 1, first):
            yield (first,) + rest


def remove_corner(shape, index):
    """Remove the last box in row index, assumed to be a removable corner."""
    new_length = shape[index] - 1
    return shape[:index] + ((new_length,) if new_length else ()) + shape[index + 1:]


@lru_cache(maxsize=None)
def branches_to_row(shape, k):
    """Count standard tableaux of skew shape shape/(k), zero if absent."""
    if sum(shape) < k or (k and (not shape or shape[0] < k)):
        return 0
    if sum(shape) == k:
        return int(shape == ((k,) if k else ()))
    return sum(
        branches_to_row(remove_corner(shape, index), k)
        for index, row_length in enumerate(shape)
        if index == len(shape) - 1 or row_length > shape[index + 1]
    )


def floor_formula(n, d, k):
    quotient, remainder = divmod(n, d)
    balanced_counts = ((d - remainder) * comb(quotient, k)
                       + remainder * comb(quotient + 1, k))
    return Fraction(comb(d + k - 1, k) * balanced_counts, d * comb(n, k))


def check(max_n, max_d):
    triples = 0
    eigenvalues = 0
    for n in range(1, max_n + 1):
        for d in range(1, max_d + 1):
            shapes = list(partitions(n, d))
            quotient, remainder = divmod(n, d)
            balanced = (quotient + 1,) * remainder
            if quotient:
                balanced += (quotient,) * (d - remainder)
            for k in range(1, n + 1):
                spectra = {
                    shape: Fraction(branches_to_row(shape, k), branches_to_row(shape, 0))
                    for shape in shapes
                }
                observed = min(spectra.values())
                predicted = floor_formula(n, d, k)
                if observed != predicted:
                    raise ValueError((n, d, k, "floor", observed, predicted))
                minimizers = {shape for shape, value in spectra.items() if value == observed}
                if balanced not in minimizers:
                    raise ValueError((n, d, k, "balanced shape missing", minimizers))
                if 2 <= k <= (n + d - 1) // d and minimizers != {balanced}:
                    raise ValueError((n, d, k, "unexpected minimizer", minimizers))
                triples += 1
                eigenvalues += len(spectra)
    print(f"PASS: {triples} parameter triples, {eigenvalues} exact sector eigenvalues")
    print(f"Ranges: 1 <= n <= {max_n}, 1 <= d <= {max_d}, 1 <= k <= n")
    print("Balanced shape minimizes all k and is unique throughout the stated rigidity range.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=18)
    parser.add_argument("--max-d", type=int, default=8)
    args = parser.parse_args()
    if min(args.max_n, args.max_d) < 1:
        parser.error("bounds must be positive")
    check(args.max_n, args.max_d)
