"""Exact finite checks for universal_square_packings.tex.

Run: python3 verify_packings.py --levels 24
All positions at generation n have implicit denominator 112**n.
"""
import argparse
from fractions import Fraction
from itertools import combinations

SEED = (
    (0, 62, 50), (50, 77, 35), (85, 85, 27), (85, 77, 8), (93, 66, 19),
    (50, 62, 15), (65, 60, 17), (82, 66, 11), (82, 60, 6), (88, 42, 24),
    (0, 33, 29), (29, 37, 25), (54, 53, 9), (63, 60, 2), (63, 53, 7),
    (70, 42, 18), (54, 37, 16), (70, 0, 42), (29, 33, 4), (33, 0, 37), (0, 0, 33),
)
P, Q, DEN = 17, 19, 112


def check_seed():
    occupied = set()
    sides = set()
    for x, y, side in SEED:
        assert 0 <= x <= DEN - side and 0 <= y <= DEN - side
        assert side > 0 and side not in sides
        sides.add(side)
        cells = {(i, j) for i in range(x, x + side) for j in range(y, y + side)}
        assert occupied.isdisjoint(cells)
        occupied.update(cells)
    assert len(occupied) == DEN**2
    for s in sides - {P, Q}:
        assert s % P and s % Q


def place(parent, seed_tile, generation):
    x, y, length = parent
    sx, sy, side = seed_tile
    if generation % 2:
        sx, sy = DEN - side - sx, DEN - side - sy
    return DEN * x + length * sx, DEN * y + length * sy, length * side


def check_grandchildren():
    marks = [t for t in SEED if t[2] in (P, Q)]
    for parity in (0, 1):
        children = [place((0, 0, 1), t, parity) for t in marks]
        left, right = sorted(children)
        assert right[0] - left[0] - left[2] == 11
        for child in children:
            for seed in marks:
                x, y, s = place(child, seed, parity + 1)
                assert 0 < x < x + s < DEN**2
                assert 0 < y < y + s < DEN**2


def disjoint_closed(a, b):
    ax, ay, sa = a
    bx, by, sb = b
    return ax + sa < bx or bx + sb < ax or ay + sa < by or by + sb < ay


def check_path(levels, balanced):
    active = [(0, 0, 1)]
    depths = [0]
    terminal = set()
    for n in range(levels):
        split = depths.index(min(depths)) if balanced else n
        children = {}
        next_depths = {}
        current_terminal = set()
        denominator = DEN ** (n + 1)
        for i, parent in enumerate(active):
            for seed in SEED:
                piece = place(parent, seed, n)
                side = seed[2]
                continues = (side == Q and i <= split) or (side == P and i >= split)
                if continues:
                    index = i + (side == P)
                    assert index not in children
                    children[index] = piece
                    next_depths[index] = depths[i] + (i == split)
                else:
                    size = Fraction(piece[2], denominator)
                    assert size not in terminal and size not in current_terminal
                    current_terminal.add(size)
        expected = {Fraction(P**i * Q**(n-i) * s, denominator)
                    for i in range(n+1) for _, _, s in SEED if s not in (P, Q)}
        expected.update(Fraction(P**i * Q**(n+1-i), denominator) for i in range(1, n+1))
        assert expected == current_terminal
        terminal.update(current_terminal)
        active = [children[i] for i in range(n+2)]
        depths = [next_depths[i] for i in range(n+2)]
        assert [piece[2] for piece in active] == [P**i * Q**(n+1-i) for i in range(n+2)]
        assert all(disjoint_closed(a, b) for a, b in combinations(active, 2))
        if balanced:
            assert max(depths) - min(depths) <= 1
    denominator = DEN**levels
    accumulated_area = sum(t*t for t in terminal)
    active_area = Fraction(sum(s*s for _, _, s in active), denominator**2)
    assert accumulated_area + active_area == 1
    return terminal


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, default=24)
    args = parser.parse_args()
    if args.levels < 1:
        parser.error("levels must be positive")
    check_seed()
    check_grandchildren()
    balanced_sizes = check_path(args.levels, balanced=True)
    comb_sizes = check_path(args.levels, balanced=False)
    assert balanced_sizes == comb_sizes
    print(f"Verified the seed, marked geometry, and two schedules through {args.levels} levels.")
    print(f"Each has the same {len(comb_sizes)} distinct terminal sizes and exact area balance.")
