#!/usr/bin/env python3
"""Verify the delivered reference algorithms using exact independent sums.

This validates finite identities and implementation, not the accepted fast
primitive or any asymptotic lower bound. Requires only Python >=3.10.
"""
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
import subset_algebra as sa


def direct_profiles(f, modulus=None):
    n = sa.dimension(f)
    table = [[0] * (n + 1) for _ in f]
    table[0][0] = 1
    for s in range(1, len(f)):
        first = s & -s
        rest = s ^ first
        t = rest
        while True:
            block = t | first
            remaining = s ^ block
            for k in range(n):
                table[s][k + 1] += f[block] * table[remaining][k]
            if t == 0:
                break
            t = (t - 1) & rest
        table[s] = [sa.red(x, modulus) for x in table[s]]
    return table


def brute_hypergraph(n, edges, vertex_mask, modulus=None):
    local = [(e, w) for e, w in edges if e & vertex_mask == e]
    answer = [0] * (n + 1)
    for selected in range(1 << len(local)):
        parents = list(range(n))

        def root(v):
            while parents[v] != v:
                v = parents[v]
            return v

        weight = 1
        for i, (edge, w) in enumerate(local):
            if selected >> i & 1:
                weight *= w
                vertices = [v for v in range(n) if edge >> v & 1]
                for v in vertices[1:]:
                    parents[root(v)] = root(vertices[0])
        count = len({root(v) for v in range(n) if vertex_mask >> v & 1})
        answer[count] += weight
    return [sa.red(x, modulus) for x in answer]


@dataclass(frozen=True)
class Dual:
    value: object
    tangent: object = 0

    @staticmethod
    def lift(x):
        return x if isinstance(x, Dual) else Dual(x)

    def __add__(self, other):
        other = Dual.lift(other)
        return Dual(self.value + other.value, self.tangent + other.tangent)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.tangent)

    def __sub__(self, other):
        return self + -Dual.lift(other)

    def __rsub__(self, other):
        return Dual.lift(other) + -self

    def __mul__(self, other):
        other = Dual.lift(other)
        return Dual(self.value * other.value, self.tangent * other.value + self.value * other.tangent)

    __rmul__ = __mul__

    def __eq__(self, other):
        other = Dual.lift(other)
        return self.value == other.value and self.tangent == other.tangent


def main():
    rng = Random(20261201)
    counts = {key: 0 for key in ["ranked_products", "rank_truncations", "transpose_identities", "partition_kernels", "partition_profiles", "bell_group_identities", "characteristic_two_identity", "jacobian_identities", "graph_cases", "hypergraph_cases", "induced_values", "walsh_factorizations"]}
    for mod in [None, 2, 3, 5, 101]:
        for n in range(8):
            size = 1 << n
            for repeat in range(3):
                a = [sa.red(rng.randrange(-4, 5), mod) for _ in range(size)]
                b = [sa.red(rng.randrange(-4, 5), mod) for _ in range(size)]
                w = [sa.red(rng.randrange(-4, 5), mod) for _ in range(size)]
                expected = sa.subset_product_naive(a, b, mod)
                assert sa.subset_product(a, b, mod) == expected
                counts["ranked_products"] += 1
                for r in range(n + 1):
                    actual = sa.subset_product(a, b, mod, cutoff=r)
                    assert actual == [x if s.bit_count() <= r else 0 for s, x in enumerate(expected)]
                    counts["rank_truncations"] += 1
                assert sa.zeta(sa.zeta(a, mod), mod, inverse=True) == a
                adj = sa.transpose_product(a, w, mod)
                assert sa.red(sum(x * y for x, y in zip(expected, w)), mod) == sa.red(sum(x * y for x, y in zip(b, adj)), mod)
                counts["transpose_identities"] += 1
                f, g = [0] + a[1:], [0] + b[1:]
                phi = [sa.red(rng.randrange(-4, 5), mod) for _ in range(n + 1)]
                table = direct_profiles(f, mod)
                observed = sa.partition_kernel(f, phi, mod)
                assert observed == [sa.red(sum(x * y for x, y in zip(row, phi)), mod) for row in table]
                counts["partition_kernels"] += 1
                profile = sa.partition_profile(f, w, mod)
                assert profile == [sa.red(sum(w[s] * table[s][k] for s in range(size)), mod) for k in range(n + 1)]
                counts["partition_profiles"] += 1
                bellf, bellg = sa.bell(f, mod), sa.bell(g, mod)
                assert sa.bell([sa.red(x + y, mod) for x, y in zip(f, g)], mod) == sa.subset_product(bellf, bellg, mod)
                counts["bell_group_identities"] += 1
                c, inv = sa.connected_and_inverse(bellf, mod)
                assert c == f
                assert sa.subset_product(bellf, inv, mod) == [1] + [0] * (size - 1)
                if mod == 2:
                    assert inv == bellf
                    counts["characteristic_two_identity"] += 1
                if mod != 2:
                    # H = Z D R Z R. A direct Walsh sum is independent of Z.
                    first = sa.zeta(a[::-1], mod)[::-1]
                    middle = [sa.red((-2) ** s.bit_count() * x, mod) for s, x in enumerate(first)]
                    actual = sa.zeta(middle, mod)
                    direct = [sa.red(sum((-1) ** (s & t).bit_count() * a[t] for t in range(size)), mod) for s in range(size)]
                    assert actual == direct
                    counts["walsh_factorizations"] += 1
        for n in range(6):
            for repeat in range(6):
                edges = [(u, v, rng.randrange(-2, 4)) for u in range(n) for v in range(u + 1, n) if rng.randrange(2)]
                q = rng.randrange(-2, 5)
                data = sa.graph_component_data(n, edges, q, mod)
                hyperedges = [((1 << u) | (1 << v), w) for u, v, w in edges]
                assert data["coefficients"] == brute_hypergraph(n, hyperedges, (1 << n) - 1, mod)
                counts["graph_cases"] += 1
                for s in range(1 << n):
                    direct = brute_hypergraph(n, hyperedges, s, mod)
                    assert data["all_induced_values"][s] == sa.polynomial_value(direct, q, mod)
                    counts["induced_values"] += 1
        for n in range(1, 5):
            for repeat in range(5):
                edges = [(rng.randrange(1, 1 << n), rng.randrange(-2, 4)) for _ in range(6)]
                q = rng.randrange(-1, 4)
                a = sa.hypergraph_all_edge_subgraphs(n, edges, mod)
                data = sa.component_data(a, q, mod)
                assert data["coefficients"] == brute_hypergraph(n, edges, (1 << n) - 1, mod)
                for s in range(1 << n):
                    direct = brute_hypergraph(n, edges, s, mod)
                    assert data["all_induced_values"][s] == sa.polynomial_value(direct, q, mod)
                    counts["induced_values"] += 1
                counts["hypergraph_cases"] += 1
    for n in range(1, 6):
        size = 1 << n
        h = [0] + [rng.randrange(-3, 4) for _ in range(size - 1)]
        singleton = [1 if s.bit_count() == 1 else 0 for s in range(size)]
        duals = [Dual(x, y) for x, y in zip(singleton, h)]
        derivative = [Dual.lift(x).tangent for x in sa.bell(duals)]
        assert derivative == sa.zeta(h)
        counts["jacobian_identities"] += 1
        c, _ = sa.connected_and_inverse([Dual(1, x) for x in h])
        assert [Dual.lift(x).tangent for x in c] == sa.zeta(h, inverse=True)
        counts["jacobian_identities"] += 1
        base = [Fraction(-1, 2) ** s.bit_count() for s in range(size)]
        _, inverse = sa.connected_and_inverse([Dual(x, y) for x, y in zip(base, h)])
        assert [Dual.lift(x).tangent for x in inverse] == [-x for x in sa.zeta(h)]
        counts["jacobian_identities"] += 1
    example = sa.chromatic_polynomial(4, [(0, 1), (1, 2), (2, 3), (0, 3)])
    assert example == [0, -3, 6, -4, 1]
    report = {"status": "PASS", "counts": counts, "domains": ["integers", "rationals", "F2", "F3", "F5", "F101"], "cycle4_chromatic_coefficients": example, "scope": "Exact finite checks of the delivered classical reference implementation and mathematical reductions; no fast-source primitive or lower bound is tested."}
    (ROOT / "verification" / "reference_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
