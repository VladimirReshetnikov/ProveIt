#!/usr/bin/env python3
"""Exhaustively compare line sums with the explicit box expansion over Z/mZ."""

from itertools import product
from math import prod


def check(sizes, modulus):
    cells = list(product(*(range(size) for size in sizes)))
    interior = [cell for cell in cells if all(cell)]
    lookup = {cell: idx for idx, cell in enumerate(cells)}
    lines = []
    for axis, size in enumerate(sizes):
        for base in cells:
            if base[axis] == 0:
                lines.append([lookup[base[:axis] + (i,) + base[axis + 1:]]
                              for i in range(size)])
    signs = [[prod(int(hj == aj) - int(hj == 0) for hj, aj in zip(h, a))
              for a in interior] for h in cells]
    seen = set()
    for arr in product(range(modulus), repeat=len(cells)):
        if any(sum(arr[i] for i in line) % modulus for line in lines):
            continue
        payload = tuple(arr[lookup[a]] for a in interior)
        restored = tuple(sum(sign * val for sign, val in zip(row, payload)) % modulus
                         for row in signs)
        assert restored == arr and payload not in seen
        seen.add(payload)
    assert len(seen) == modulus ** prod(size - 1 for size in sizes)
    for col in zip(*signs):
        assert set(col) <= {-1, 0, 1} and sum(map(abs, col)) == 2 ** len(sizes)
    print(f"axes={sizes} modulus={modulus} all_arrays={modulus ** len(cells)}"
          f" balanced_arrays={len(seen)}")


if __name__ == '__main__':
    for test in [((4, 4), 2), ((2, 3), 4), ((2, 3), 3), ((2, 2, 2), 2),
                 ((1, 2), 4), ((), 3)]:
        check(*test)
