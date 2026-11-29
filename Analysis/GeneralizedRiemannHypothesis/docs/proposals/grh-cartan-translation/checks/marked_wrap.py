#!/usr/bin/env python3
"""Check the p-th power on a coordinate basis with coefficients u + eps*v.
The unmarked coordinates may be translated arbitrarily. One representative
for each value of the marked coordinate therefore covers the entire basis.
"""
import json
from collections import defaultdict
from itertools import product


def apply_lift(vector, p):
    result = defaultdict(lambda: [0, 0])
    for point, (plain, carry) in vector.items():
        for i, digit in enumerate(point):
            target = point[:i] + ((digit + 1) % p,) + point[i + 1:]
            pair = result[target]
            pair[0] += plain
            pair[1] += carry + (plain if i == 0 and digit == 0 else 0)
    return {point: (u % p, v % p) for point, (u, v) in result.items()
            if u % p or v % p}


def check(n, p):
    # For the small spaces, check every point; elsewhere use the symmetry
    # of translation in each unmarked coordinate.
    entire = p ** n <= 100
    labels = (product(range(p), repeat=n) if entire else
              ((i,) + (0,) * (n - 1) for i in range(p)))
    checked = 0
    for a in labels:
        for u, v in [(1, 0), (0, 1)]:
            vector = {a: (u, v)}
            for k in range(1, p + 1):
                vector = apply_lift(vector, p)
                assert all((sum(b) - sum(a) - k) % p == 0 for b in vector)
            expected = (n * u % p, (n * v + u) % p)
            assert vector == ({a: expected} if any(expected) else {})
            checked += 1
    return dict(coordinates=n, prime=p, basis_inputs_checked=checked,
                all_labels=entire, dimension_per_grade=p ** (n - 1))


print(json.dumps([check(n, p) for n, p in
                  [(1, 2), (2, 2), (3, 2), (2, 3), (3, 3), (6, 3),
                   (5, 5), (7, 7)]], indent=2))
