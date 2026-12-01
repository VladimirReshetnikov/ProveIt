#!/usr/bin/env python3
"""Exact torsion-length examples for the two-precision descent."""
from itertools import combinations_with_replacement


def profile(e, exponents):
    return tuple(sum(min(k, b) for b in exponents) for k in range(e + 1))


def rank(values):
    e = len(values) - 1
    return (e + 1) * values[-1] + e - values.index(values[-1])


def main():
    old, new = profile(2, [1, 1]), profile(2, [0, 2])
    assert (old, new, rank(old), rank(new)) == ((0, 2, 2), (0, 1, 2), 7, 6)
    old, new = profile(3, [2] * 5), profile(3, [3] + [1] * 7)
    assert (old, new, sum(old), sum(new)) == ((0, 5, 10, 10), (0, 8, 9, 10), 25, 27)
    assert (rank(old), rank(new)) == (41, 40)
    active = inactive = 0
    for e in range(1, 6):
        profiles = {profile(e, ds) for d in range(5)
                    for ds in combinations_with_replacement(range(1, e + 1), d)}
        for f in profiles:
            for g in profiles:
                if all(y <= x for x, y in zip(f, g)):
                    assert rank(g) <= rank(f)
                    inactive += 1
                if g[-1] <= f[-1] and any(f[k] == f[-1] and g[k] < f[k] for k in range(1, e + 1)):
                    assert rank(g) < rank(f)
                    active += 1
    print('Two matrix/module examples reproduced. Rank drops 7 to 6 and 41 to 40.')
    print(f'Tested {active} active comparisons and {inactive} weak comparisons.')


if __name__ == '__main__':
    main()
