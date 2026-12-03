"""Differential checks of chart queries with sparse row/column repair."""

from fractions import Fraction
from itertools import combinations, product
from math import inf
from random import Random

from hybrid import HybridExposure
from oracle import Arc, GeodesicExposure


def minimum_vertex_cover(pairs):
    """Exhaustively choose row endpoints, then use every required column."""
    rows = sorted({u for u, _ in pairs})
    best = len(rows)
    for count in range(best + 1):
        for chosen in combinations(rows, count):
            chosen = set(chosen)
            needed_columns = {v for u, v in pairs if u not in chosen}
            best = min(best, count + len(needed_columns))
    return best


def obstructed_grid():
    cells = [(x, y) for x in range(3) for y in range(3) if (x, y) != (1, 0)]
    arcs = [Arc(i, j) for i, (x, y) in enumerate(cells) for j, (u, v) in enumerate(cells)
            if abs(x - u) + abs(y - v) == 1]
    charts = [[a * x + b * y for x, y in cells] for a, b in product((-1, 1), repeat=2)]
    return len(cells), arcs, charts


def main():
    rng = Random(20603)
    graphs = evaluations = asymmetric_repairs = 0
    cases = [obstructed_grid()]
    # Both stars have a minimum residual cover of size 1. The in-star forces
    # one column repair after the greedy matching initially chooses a row.
    for transpose in (False, True):
        arcs = [Arc(v, 0) if transpose else Arc(0, v) for v in range(1, 8)]
        cases.append((8, arcs, [[0] * 8]))
    for trial in range(12):
        n = 2 + trial % 5
        arcs = [Arc(i, j, rng.randrange(1, 4), rng.randrange(-3, 4))
                for i in range(n) for j in range(n) if rng.randrange(4) == 0]
        phi = [rng.randrange(2) for _ in range(n)]
        cases.append((n, arcs, [phi] if trial % 2 else [[0] * n]))

    for index, (n, arcs, charts) in enumerate(cases):
        traffic = [[rng.randrange(-1, 4) for _ in range(n)] for _ in range(n)]
        for modulus in (None, 101):
            base = GeodesicExposure(n, arcs, traffic, modulus, normalize=index < 3)
            oracle = HybridExposure(base, charts, cutoff=2)
            if index == 0:
                # (0,0) and (2,0) have Manhattan distance 2 and graph distance 4.
                assert base.distance[0][5] == 4 and oracle.owner[0][5] == -1
            for t in range(11):
                mark = (list(range(n)) if t == 0 else
                        [v for v in range(n) if rng.random() < t / 11])
                delta = {v: rng.choice((-1, 0, -3, 1, 2)) for v in mark}
                if modulus is None and mark and t % 2 == 0:
                    delta[mark[0]] = Fraction(2, 3)
                residual = [(u, v) for u in mark for v in mark
                            if oracle.owner[u][v] == -1 and base.distance[u][v] != inf]
                minimum = minimum_vertex_cover(residual)
                assert oracle.weighted_mass(delta) == base.weighted_mass(delta)
                assert oracle.mass_and_gradient(delta) == base.mass_and_gradient(delta)
                assert oracle.leave_one_out(delta) == base.leave_one_out(delta)
                assert oracle.group_exposure(mark) == base.group_exposure(mark)
                assert oracle.group_leave_one_out(mark) == base.group_leave_one_out(mark)
                assert len(residual) == oracle.last_residual_pairs
                assert oracle.last_matching_size <= minimum
                assert minimum <= oracle.last_repair_lines <= 2 * oracle.last_matching_size
                if index == 2 and t == 0:
                    assert (minimum, oracle.last_repair_lines) == (1, 2)
                    asymmetric_repairs += 1
                evaluations += 1
            graphs += 1

    print("Seed 20603")
    print(f"Checked {evaluations} mark vectors over {graphs} graph/field cases.")
    print("Verified masses, all derivatives, both leave-one-out outputs, and group scores.")
    print("Computed the exact minimum residual cover for every query and verified the factor-two bound.")
    print(f"Checked {asymmetric_repairs} forced mixed row/column repairs with minimum cover one.")
    print("Tested a grid with an obstacle, opposing stars, and random directed graphs.")
    print("PASS")


if __name__ == "__main__":
    main()
