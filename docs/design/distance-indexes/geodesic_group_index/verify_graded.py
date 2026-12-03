"""Differential tests for the executable potential-cover/Strassen index."""

from fractions import Fraction
from itertools import product
from random import Random

from graded import GradedExposure
from hybrid import HybridExposure
from oracle import Arc, GeodesicExposure


def reject(action, message):
    try:
        action()
    except ValueError as error:
        assert message in str(error)
    else:
        raise AssertionError("Expected rejection")


def compare(base, potentials, queries, raw_demands=None):
    fast = GradedExposure(base, potentials, cutoff=1)
    built = GradedExposure.build(
        base.n, base.arcs, base.demand if raw_demands is None else raw_demands,
        potentials, base.modulus, normalize=raw_demands is not None, cutoff=1)
    assert built.owner == fast.owner
    for name in ("distance", "paths", "response", "demand", "row_mass", "column_mass", "baseline"):
        assert getattr(built.oracle, name) == getattr(base, name), name
    nodes_mass = nodes_grad = 0
    for marks in queries:
        assert fast.weighted_mass(marks) == base.weighted_mass(marks)
        nodes_mass += fast.last_strassen_nodes
        assert fast.mass_and_gradient(marks) == base.mass_and_gradient(marks)
        nodes_grad += fast.last_strassen_nodes
        assert fast.group_exposure(marks) == base.group_exposure(marks)
        assert built.group_leave_one_out(marks) == base.group_leave_one_out(marks)
    return nodes_mass, nodes_grad, built.build_strassen_nodes


def main():
    rng = Random(614927)
    n_mass = n_grad = n_build = n_queries = n_graphs = 0

    def run(base, potentials, queries, raw_demands=None):
        nonlocal n_mass, n_grad, n_build, n_queries, n_graphs
        mass_count, grad_count, build_count = compare(base, potentials, queries, raw_demands)
        n_build += build_count
        n_mass += mass_count
        n_grad += grad_count
        n_queries += len(queries)
        n_graphs += 1

    # Paths in an arbitrary graded DAG may have gaps, branches, parallel
    # arcs, and mutually unreachable endpoints. Mix negative and zero masses.
    for case in range(21):
        n = 3 + case % 6
        phi = [3 * i + i * i for i in range(n)]
        rows = [[rng.randrange(-3, 4) for _ in range(n)] for _ in range(n)]
        arcs = [Arc(i, j, phi[j] - phi[i], rng.randrange(-2, 4))
                for i in range(n) for j in range(i + 1, n) if rng.randrange(3)]
        if arcs:
            arcs.append(Arc(arcs[0].u, arcs[0].v, arcs[0].length, -arcs[0].weight))
        modulus = (None, 7, 12)[case % 3]
        base = GeodesicExposure(n, arcs, rows, modulus)
        queries = [{}, {n - 1: 0}, dict.fromkeys(range(n), -1)]
        for _ in range(8):
            chosen = rng.sample(range(n), rng.randrange(1, n + 1))
            if modulus is None:
                queries.append({v: Fraction(rng.randrange(-3, 4), rng.randrange(1, 5))
                                for v in chosen})
            else:
                queries.append({v: rng.randrange(-4, 6) for v in chosen})
        run(base, [phi], queries)

    # A bidirectional grid needs all four signed coordinates to cover the
    # two diagonal directions and their reverses. The optional isolated
    # vertex tests that unreachable pairs need no owner.
    for modulus in (None, 101, 35):
        positions = list(product(range(3), repeat=2))
        n = len(positions) + 1
        arcs = [Arc(i, j, 2 * abs(x - a) + 3 * abs(y - b))
                for i, (x, y) in enumerate(positions)
                for j, (a, b) in enumerate(positions)
                if abs(x - a) + abs(y - b) == 1]
        potentials = [[sx * 2 * x + sy * 3 * y for x, y in positions] + [0]
                      for sx, sy in product((-1, 1), repeat=2)]
        traffic = [[rng.randrange(-3, 5) for _ in range(n)] for _ in range(n)]
        base = GeodesicExposure(n, arcs, traffic, modulus, normalize=True)
        full = GradedExposure(base, potentials, cutoff=1)
        assert set(full.owner[i][j] for i in range(9) for j in range(9)) == {0, 1, 2, 3}
        assert full.owner[0][9] == full.owner[9][0] == -1
        reject(lambda: GradedExposure(base, potentials[:-1]), "No potential")
        reject(lambda: GradedExposure(base, [[100 * j for j in range(n)]]), "arc length")
        reject(lambda: full.weighted_mass({-1: 1}), "vertex")
        queries = [{}, {4: 0}, dict.fromkeys(range(n), -1)]
        for _ in range(8):
            chosen = rng.sample(range(n), rng.randrange(1, n + 1))
            queries.append({v: rng.randrange(-3, 4) for v in chosen})
        run(base, potentials, queries, traffic)

    # On the diamond, isolate a normalized rational probability and a zero
    # delta whose true derivative is nonzero.
    arcs = [Arc(0, 1), Arc(0, 2), Arc(1, 3), Arc(2, 3)]
    traffic = [[0] * 4 for _ in range(4)]
    traffic[0][3] = 1
    base = GeodesicExposure(4, arcs, traffic, normalize=True)
    index = GradedExposure(base, [(0, 1, 1, 2)], cutoff=1)
    assert index.group_exposure([1]) == Fraction(1, 2)
    assert index.mass_and_gradient({1: 0, 2: -1}) == (
        Fraction(1, 2), {1: Fraction(1, 2), 2: Fraction(1, 2)})
    run(base, [(0, 1, 1, 2)], [{1: 0, 2: -1}, {0: Fraction(2, 3), 3: -1}], traffic)

    # Every arc is tight in some coordinate, yet no tight path covers 0->2.
    partial = [[0, 1, 1], [0, 0, 1]]
    chain = [Arc(0, 1), Arc(1, 2)]
    demand = [[1] * 3 for _ in range(3)]
    reject(lambda: GradedExposure.build(3, chain, demand, partial), "every reachable")
    reject(lambda: GradedExposure.build(3, chain, demand, [[0, 0, 0]]), "arc's endpoint")
    reject(lambda: GradedExposure.build(4, arcs, traffic, [[0, 1, 1, 2]], 2,
                                        normalize=True), "not invertible")
    slow = GeodesicExposure(3, chain, demand)
    mask = HybridExposure(slow, partial)
    assert mask.owner[0][2] == mask.owner[2][0] == -1
    assert mask.owner[0][1] >= 0 and mask.owner[1][2] >= 0
    # A slack arc can have a covered endpoint pair via a different tight path.
    arcs = chain + [Arc(0, 2, 3)]
    run(GeodesicExposure(3, arcs, demand), [[0, 1, 2]], [{}, {1: -1}])
    assert min(n_mass, n_grad, n_build) > 0
    print("Seed 614927")
    print(f"Checked {n_graphs} fixed graph/coefficient instances and {n_queries} query sets.")
    print("Compared mass, group exposure, marked gradients and all group leave-one-out values.")
    print("Verified fast-build distance, path, response, owner and normalized-demand tables.")
    print("Checked rejection of an incomplete cover whose union contains every arc.")
    print("Checked normalized rational and modular coefficients, zero divisors, unreachable pairs,")
    print("cancellations, disallowed covers, signed multipliers, and a four-potential Manhattan grid.")
    print(f"Actual Strassen recursion nodes in the full builds: {n_build}.")
    print(f"Actual Strassen recursion nodes in the mass checks: {n_mass}.")
    print(f"Actual Strassen recursion nodes in the mass-and-gradient checks: {n_grad}.")
    print("PASS")


if __name__ == "__main__":
    main()
