"""Deterministic differential tests. Run with python3 verify.py."""

from fractions import Fraction
from itertools import combinations, product
from math import inf, prod
from random import Random

from oracle import Arc, GeodesicExposure


def enumerate_geodesics(n, arcs):
    """Enumerate simple paths by DFS, retaining every minimum-length one."""
    outgoing = [[] for _ in range(n)]
    for arc in arcs:
        outgoing[arc.u].append(arc)
    result = [[[] for _ in range(n)] for _ in range(n)]
    distance = [[inf] * n for _ in range(n)]
    for s in range(n):
        def visit(path, length, weight):
            t = path[-1]
            if length < distance[s][t]:
                result[s][t].clear()
                distance[s][t] = length
            if length == distance[s][t]:
                result[s][t].append((path, weight))
            for arc in outgoing[t]:
                if arc.v not in path:
                    visit(path + (arc.v,), length + arc.length, weight * arc.weight)

        visit((s,), 0, 1)
    return distance, result


def explicit_mass(paths, demands, deltas, p):
    return sum(
        demands[s][t] * weight * prod(1 + deltas.get(v, 0) for v in path)
        for s, row in enumerate(paths) for t, entries in enumerate(row)
        for path, weight in entries
    ) % p


def explicit_exposure(paths, demands, group, p):
    return sum(
        demands[s][t] * weight
        for s, row in enumerate(paths) if s not in group
        for t, entries in enumerate(row) if t not in group
        for path, weight in entries if any(v in group for v in path[1:-1])
    ) % p


def doubled_mass_and_gradient(index, deltas):
    """Independent masked matrix closure, with direct cubic scalar products."""
    vertices = list(deltas)
    k = len(vertices)
    d = [[index.distance[u][v] for v in vertices] for u in vertices]
    h = [[index.response[u][v] for v in vertices] for u in vertices]
    kernel = [[index.paths[u][v] if u != v else 0 for v in vertices] for u in vertices]
    delta = [deltas[v] for v in vertices]

    def reduce(value):
        return value if index.modulus is None else value % index.modulus

    def star(a, b):
        return [[reduce(sum(
            a[i][t] * b[t][j] for t in range(k)
            if d[i][j] != inf and d[i][t] + d[t][j] == d[i][j]
        )) for j in range(k)] for i in range(k)]

    def add(a, b):
        return [[reduce(a[i][j] + b[i][j]) for j in range(k)] for i in range(k)]

    identity = [[int(i == j) for j in range(k)] for i in range(k)]
    power = [[reduce(kernel[i][j] * delta[j]) for j in range(k)] for i in range(k)]
    partial = identity
    terms = 1
    while terms < k:
        partial = add(partial, star(partial, power))
        power = star(power, power)
        terms *= 2
    chain = [[reduce(delta[i] * partial[i][j]) for j in range(k)] for i in range(k)]
    mass = reduce(index.baseline + sum(h[i][j] * chain[i][j] for i in range(k) for j in range(k)))
    # dC = (I + C star K) star dDelta star (I + K star C).
    left = add(identity, star(chain, kernel))
    right = add(identity, star(kernel, chain))
    gradient = {
        vertices[t]: reduce(sum(
            h[i][j] * left[i][t] * right[t][j] for i in range(k) for j in range(k)
            if d[i][j] != inf and d[i][t] + d[t][j] == d[i][j]
        ))
        for t in range(k)
    }
    return mass, gradient


def check_graph(n, arcs, demands, p, rng, *, exhaustive=False, normalize=False):
    index = GeodesicExposure(n, arcs, demands, p, normalize=normalize)
    d, paths = enumerate_geodesics(n, arcs)
    assert index.distance == d
    z = [[sum(weight for _, weight in paths[s][t]) % p for t in range(n)] for s in range(n)]
    assert index.paths == z
    w = [[value % p for value in row] for row in demands]
    if normalize:
        for s in range(n):
            for t in range(n):
                if d[s][t] == inf:
                    w[s][t] = 0
                elif w[s][t]:
                    w[s][t] = w[s][t] * pow(z[s][t], -1, p) % p
    assert index.demand == w
    # This independent four-index formula includes no interior path factor z[i][j].
    for i in range(n):
        for j in range(n):
            expected = sum(
                w[s][t] * z[s][i] * z[j][t] for s in range(n) for t in range(n)
                if d[s][t] != inf and d[s][i] + d[i][j] + d[j][t] == d[s][t]
            ) % p
            assert index.response[i][j] == expected

    count_mass = count_exposure = 0
    if exhaustive:
        values = product((-1, 0, 2), repeat=n)
    else:
        values = [
            tuple(rng.choice((-1, 0, 0, 1, -3, p, p + 1)) for _ in range(n))
            for _ in range(18)
        ]
    for seq in values:
        deltas = {i: value for i, value in enumerate(seq) if value != 0}
        assert index.weighted_mass(deltas) == explicit_mass(paths, w, deltas, p)
        full, gradient = index.mass_and_gradient(dict(enumerate(seq)))
        assert (full, gradient) == doubled_mass_and_gradient(index, dict(enumerate(seq)))
        assert index.weighted_mass(deltas) == doubled_mass_and_gradient(index, deltas)[0]
        assert full == explicit_mass(paths, w, deltas, p)
        removed = index.leave_one_out(dict(enumerate(seq)))
        for i in range(n):
            before = explicit_mass(paths, w, deltas | {i: 0}, p)
            after = explicit_mass(paths, w, deltas | {i: 1}, p)
            assert gradient[i] == (after - before) % p
            assert removed[i] == before
        count_mass += 1
    all_groups = (set(group) for k in range(n + 1) for group in combinations(range(n), k))
    for group in all_groups:
        assert index.group_exposure(group) == explicit_exposure(paths, w, group, p)
        removed = index.group_leave_one_out(group)
        assert removed == {
            v: explicit_exposure(paths, w, group - {v}, p) for v in group
        }
        count_exposure += 1
    return count_mass, count_exposure


def main():
    rng = Random(20261203)
    mass = exposure = graphs = 0
    # The isolated vertex, directed cycle, parallel arcs, positive loop and
    # unequal-length alternatives also exercise endpoint inclusion.
    cases = [
        (1, [Arc(0, 0, 1, 2)], [[7]], 17, False),
        (5, [Arc(0, 1), Arc(0, 2), Arc(1, 3), Arc(2, 3),
             Arc(3, 0, 2), Arc(0, 1, 1, 2), Arc(1, 1)],
         [[(i + 1) * (j + 2) for j in range(5)] for i in range(5)], 1009, True),
        (4, [Arc(0, 1, 1, 2), Arc(0, 1, 1, -2), Arc(1, 2), Arc(2, 3),
             Arc(0, 2, 2, -3), Arc(0, 3, 5)], [[1] * 4 for _ in range(4)], 5, False),
    ]
    for n, arcs, w, p, normalized in cases:
        a, b = check_graph(n, arcs, w, p, rng, exhaustive=True, normalize=normalized)
        graphs += 1
        mass += a
        exposure += b

    for rep in range(120):
        n = 1 + rep % 7
        p = (2, 5, 101, 1009)[rep % 4]
        arcs = [
            Arc(rng.randrange(n), rng.randrange(n), rng.randrange(1, 5), rng.randrange(-3, 5))
            for _ in range(rng.randrange(n * n + 1))
        ]
        w = [[rng.randrange(-3, 5) for _ in range(n)] for _ in range(n)]
        a, b = check_graph(n, arcs, w, p, rng)
        graphs += 1
        mass += a
        exposure += b

    # Ordinary ordered-pair group betweenness on a unit-mass diamond.
    diamond = [Arc(0, 1), Arc(0, 2), Arc(1, 3), Arc(2, 3)]
    traffic = [[0] * 4 for _ in range(4)]
    traffic[0][3] = 1
    example = GeodesicExposure(4, diamond, traffic, 101, normalize=True)
    assert example.group_exposure([1]) == 51   # 1/2 mod 101
    assert example.group_exposure([1, 2]) == 1
    assert example.group_exposure([0, 1]) == 0
    exact = GeodesicExposure(4, diamond, traffic, normalize=True)
    assert exact.mass_and_gradient({0: Fraction(1, 2), 2: 1}) == doubled_mass_and_gradient(
        exact, {0: Fraction(1, 2), 2: 1}
    )
    assert exact.group_exposure([1]) == Fraction(1, 2)
    assert exact.group_exposure([1, 2]) == 1
    assert exact.group_leave_one_out([1, 2]) == {1: Fraction(1, 2), 2: Fraction(1, 2)}
    assert exact.weighted_mass({0: Fraction(1, 2), 2: 1}) == Fraction(9, 4)
    assert exact.leave_one_out({1: -1, 2: -1}) == {1: Fraction(1, 2), 2: Fraction(1, 2)}
    try:
        GeodesicExposure(4, diamond, traffic, 2, normalize=True)
    except ValueError as error:
        assert "not invertible" in str(error)
    else:
        raise AssertionError("Expected a noninvertible path-count denominator.")

    print("Seed 20261203")
    print(f"Checked {graphs} graphs against exhaustive simple-path enumeration.")
    print(f"Checked {mass} marked-vertex multiplier queries.")
    print("Checked every marked partial derivative and leave-one-out value on these queries.")
    print("Cross-checked masked-product doubling and its differential on all multiplier queries.")
    print(f"Checked {exposure} endpoint-excluding group-exposure queries.")
    print("Checked all endpoint-excluding group leave-one-out values on these queries.")
    print("Checked all distance, path-mass, and response entries on every graph.")
    print("Checked exact rational and modular betweenness on a tied directed diamond.")
    print("Checked rational multipliers and rejection of a zero modular denominator.")
    print("PASS")


if __name__ == "__main__":
    main()
