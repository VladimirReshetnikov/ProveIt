#!/usr/bin/env python3
"""Exact checks of the unit-edge planar tile and 1x1 to 3x3 tile networks.

Run alongside check_gadgets.py. Only the exact graph recurrence is reused.
The tile contains all three CNOTs and four edge switches as actual vertices.
"""

from functools import lru_cache
from itertools import permutations, product
from math import prod

from check_gadgets import Graph, k4, triangle


def switched_edge(graph, u, v, weight):
    left, right, tap = k4(graph)
    middle = graph.vertex(0)
    leaf = graph.vertex(2*weight)
    for a, b in ((u, left), (right, v), (tap, middle), (middle, leaf)):
        graph.edge(a, b)


def unit_cnot(graph, top_control):
    ci, co, tap = k4(graph)
    inverter = graph.vertex(0)
    switched_edge(graph, tap, inverter, 2)
    ti, to, parity = triangle(graph)
    graph.edge(inverter, parity)
    return (ci, ti, co, to) if top_control else (ti, ci, to, co)


@lru_cache(maxsize=None)
def tile(x):
    graph = Graph()
    row = graph.vertex(0)
    col = graph.vertex(0)
    switched_edge(graph, row, col, x)
    first, second, third = [unit_cnot(graph, side) for side in (True, False, True)]
    graph.edge(row, first[0])  # from the west
    graph.edge(col, first[1])  # from the south
    for earlier, later in ((first, second), (second, third)):
        graph.edge(earlier[2], later[0])
        graph.edge(earlier[3], later[1])
    ports = row, third[2], third[3], col  # west, north, east, south
    values = graph.signature(ports)
    for (west, north, east, south), value in values.items():
        row_arms = west + east
        col_arms = north + south
        expected = 0
        if row_arms == col_arms == 0:
            expected = 128*x
        if row_arms == col_arms == 1:
            expected = 128
        if value != expected:
            raise AssertionError((x, (west, north, east, south), value, expected))
    return values


def contract(matrix):
    n = len(matrix)
    cells = [[tile(x) for x in row] for row in matrix]
    # An internal bit is the east/south arm of the earlier tile. The west/north
    # arm of the later tile takes its complement at the separating zero monomer.
    h_count = n*(n-1)
    total = 0
    for bits in product((0, 1), repeat=2*h_count):
        weight = 1
        for i, j in product(range(n), repeat=2):
            west = 1-bits[i*(n-1)+j-1] if j > 0 else 0
            north = 1-bits[h_count + (i-1)*n+j] if i > 0 else 0
            east = bits[i*(n-1)+j] if j+1 < n else 0
            south = bits[h_count + i*n+j] if i+1 < n else 0
            weight *= cells[i][j][west, north, east, south]
            if weight == 0:
                break
        total += weight
    return total


def main():
    matrices = (
        ((-3,),),
        ((2, -3), (5, 7)),
        ((3, -2), (6, 4)),
        ((0, 1, 4), (2, -1, 3), (5, 2, 1)),
        ((-2, 1, 3), (5, 0, 1), (-3, 4, 2)),
    )
    for matrix in matrices:
        n = len(matrix)
        permanent = sum(prod(matrix[i][p[i]] for i in range(n))
                        for p in permutations(range(n)))
        value = contract(matrix)
        if value != 128**(n*n)*permanent:
            raise AssertionError((matrix, value, permanent))
        print(f"{n}x{n} tile network: exact contraction = 128^{n*n} * ({permanent})")
    count = tile.cache_info().currsize
    print(f"50-vertex unit-edge tile: verified all 16 port states at {count} weights")


if __name__ == "__main__":
    main()
