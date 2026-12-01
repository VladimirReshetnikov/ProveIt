#!/usr/bin/env python3
"""Exact boundary checks for the signed monomer–dimer gadgets (Python 3).

A port bit of 1 means that an external matching edge has used the vertex.
We delete that vertex, then sum weights of all matchings on the remainder.
The checks below all use graphs and the deletion recurrence, including the
three assembled CNOTs in the SWAP check.
"""

from functools import lru_cache
from itertools import combinations, product


class Graph:
    def __init__(self):
        self.monomers = []
        self.neighbors = []

    def vertex(self, monomer):
        i = len(self.monomers)
        self.monomers.append(monomer)
        self.neighbors.append([])
        return i

    def edge(self, u, v, weight=1):
        if u == v or any(x == v for x, _ in self.neighbors[u]):
            raise ValueError("Expected a new edge between distinct vertices")
        self.neighbors[u].append((v, weight))
        self.neighbors[v].append((u, weight))

    def signature(self, ports):
        if len(ports) != len(set(ports)):
            raise ValueError("The ports must be distinct")

        @lru_cache(maxsize=None)
        def partition(mask):
            if mask == 0:
                return 1
            low_bit = mask & -mask
            u = low_bit.bit_length() - 1
            rest = mask ^ low_bit
            total = self.monomers[u] * partition(rest)
            for v, weight in self.neighbors[u]:
                if rest & (1 << v):
                    total += weight * partition(rest ^ (1 << v))
            return total

        full = (1 << len(self.monomers)) - 1
        values = {}
        for bits in product((0, 1), repeat=len(ports)):
            used = sum(bit << port for bit, port in zip(bits, ports))
            values[bits] = partition(full ^ used)
        return values


def k4(graph):
    outer = [graph.vertex(-1) for _ in range(3)]
    center = graph.vertex(1)
    for u, v in combinations([*outer, center], 2):
        graph.edge(u, v)
    return outer


def triangle(graph):
    outer = [graph.vertex(0) for _ in range(3)]
    for u, v in combinations(outer, 2):
        graph.edge(u, v)
    return outer


def cnot(graph, control_on_top=True):
    """Return (top in, bottom in, top out, bottom out) port vertices."""
    ctrl_in, ctrl_out, tap = k4(graph)
    tar_in, tar_out, parity = triangle(graph)
    inverter = graph.vertex(0)
    graph.edge(tap, inverter, 2)
    graph.edge(inverter, parity)
    if control_on_top:
        return ctrl_in, tar_in, ctrl_out, tar_out
    return tar_in, ctrl_in, tar_out, ctrl_out


def verify(name, values, expected):
    for bits, value in values.items():
        wanted = expected(*bits)
        if value != wanted:
            raise AssertionError(f"{name}{bits}: computed {value}, expected {wanted}")
    print(f"{name}: verified {len(values)} boundary states")


def main():
    graph = Graph()
    ports = k4(graph)
    verify("K4", graph.signature(ports), lambda *bits: (2, 0, 0, 1)[sum(bits)])

    graph = Graph()
    ports = triangle(graph)
    verify("triangle", graph.signature(ports), lambda *bits: sum(bits) % 2)

    # Only the leaf carries X, so every boundary polynomial has degree <= 1.
    # Checking two integer points proves the polynomial identity exactly.
    for x in (0, 1):
        graph = Graph()
        left, right, tap = k4(graph)
        middle, leaf = graph.vertex(0), graph.vertex(2 * x)
        graph.edge(tap, middle)
        graph.edge(middle, leaf)
        verify(f"edge switch at X={x}", graph.signature((left, right)),
               lambda a, b: (2 if a == 0 else 2*x) if a == b else 0)

    graph = Graph()
    ports = cnot(graph)
    verify("CNOT", graph.signature(ports),
           lambda a, b, c, d: 2 * int((c, d) == (a, a ^ b)))

    graph = Graph()
    first = cnot(graph)
    second = cnot(graph, control_on_top=False)
    third = cnot(graph)
    for earlier, later in ((first, second), (second, third)):
        graph.edge(earlier[2], later[0])
        graph.edge(earlier[3], later[1])
    outer = (*first[:2], *third[2:])
    verify("three-CNOT SWAP", graph.signature(outer),
           lambda a, b, c, d: 8 * int((c, d) == (b, a)))


if __name__ == "__main__":
    main()
