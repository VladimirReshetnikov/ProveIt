#!/usr/bin/env python3
"""Check the sector and block-shape criterion by two finite enumerations.

The first method builds all rowwise sums of partitions from the given blocks.
Independently, the second tries placing the columns of the target Young diagram
into bins with the block capacities. No external dependencies.
"""

from argparse import ArgumentParser
from functools import lru_cache


@lru_cache(maxsize=None)
def partitions(n, max_part):
    if n == 0:
        return ((),)
    return tuple((j,)+rest for j in range(min(n, max_part), 0, -1)
                 for rest in partitions(n-j, j))


@lru_cache(maxsize=None)
def rowwise_shapes(blocks, d):
    if not blocks:
        return frozenset({(0,)*d})
    b = blocks[0]
    local = [p+(0,)*(d-len(p)) for p in partitions(b, b) if len(p) <= d]
    return frozenset(tuple(a+c for a, c in zip(shape, part))
                     for shape in rowwise_shapes(blocks[1:], d) for part in local)


@lru_cache(maxsize=None)
def fits(columns, capacities):
    if not columns:
        return not any(capacities)
    h, seen = columns[0], set()
    for j, c in enumerate(capacities):
        if c < h or c in seen:
            continue
        seen.add(c)
        rest = tuple(sorted(capacities[:j]+(c-h,)+capacities[j+1:], reverse=True))
        if fits(columns[1:], rest):
            return True
    return False


def verify(max_n, max_d):
    trials = accepted = rejected = 0
    for n in range(1, max_n+1):
        for d in range(1, min(n, max_d)+1):
            for blocks in partitions(n, n):
                shapes = rowwise_shapes(blocks, d)
                for target in partitions(n, n):
                    if len(target) > d:
                        continue
                    columns = tuple(sum(x >= j for x in target)
                                    for j in range(1, target[0]+1))
                    by_packing = fits(columns, blocks)
                    by_sums = target+(0,)*(d-len(target)) in shapes
                    if by_packing != by_sums:
                        raise AssertionError((n, d, blocks, target, by_packing, by_sums))
                    trials += 1
                    accepted += int(by_packing)
                    rejected += int(not by_packing)
    print(f"{trials} exact comparisons through n={max_n}, d={max_d}; "
          f"{accepted} feasible, {rejected} infeasible.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--max-n", type=int, default=12)
    ap.add_argument("--max-d", type=int, default=6)
    args = ap.parse_args()
    if min(args.max_n, args.max_d) < 1:
        ap.error("bounds must be positive")
    verify(args.max_n, args.max_d)
