#!/usr/bin/env python3
"""Compile signed matrices to three optical layers and check them by exact arithmetic."""
from __future__ import annotations

import argparse
import itertools
import json
import random
from dataclasses import dataclass
from functools import lru_cache
from math import factorial, prod
from pathlib import Path

# Each edge is (row, column, sign); the two vertex sets have separate numbering.
Edge = tuple[int, int, int]
Pair = tuple[int, int]


def path_expand(matrix: list[list[int]]) -> tuple[int, list[Edge]]:
    """Replace every vertex of the full n-by-n support by an odd alternating path.

    Zero matrix entries omit the corresponding external edge. Keeping its port
    makes this a single convention for matrices with zero rows or columns.
    """
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("A nonempty square matrix is required.")
    if any(value not in (-1, 0, 1) for row in matrix for value in row):
        raise ValueError("Entries must be -1, 0, or 1.")
    # Original row paths have n row-ports and n-1 column-joins.
    # Original column paths have n column-ports and n-1 row-joins.
    offset = n * n
    edges: list[Edge] = []
    for i in range(n):
        for j in range(n - 1):
            join = offset + i * (n - 1) + j
            for port in (i * n + j, i * n + j + 1):
                edges.append((port, join, 1))
                edges.append((join, port, 1))
    for i, row in enumerate(matrix):
        for j, weight in enumerate(row):
            if weight:
                edges.append((i * n + j, j * n + i, weight))
    return 2 * n * n - n, edges


def subdivide(size: int, edges: list[Edge]) -> tuple[int, list[Edge]]:
    """Replace u--v by u--a--b--c--d--v, with the weight on b--c."""
    new_edges: list[Edge] = []
    for index, (u, v, sign) in enumerate(edges):
        a = b = size + 2 * index
        c = d = a + 1
        new_edges.extend(((u, a, 1), (b, a, 1), (b, c, sign),
                          (d, c, 1), (d, v, 1)))
    return size + 2 * len(edges), new_edges


@dataclass
class Network:
    modes: int
    layers: list[list[Pair]]
    inputs: list[int]
    outputs: list[int]
    split: list[bool]
    merge: list[bool]


def compile_layers(size: int, edges: list[Edge]) -> Network:
    rows: list[list[int]] = [[] for _ in range(size)]
    cols: list[list[int]] = [[] for _ in range(size)]
    for index, (u, v, _) in enumerate(edges):
        rows[u].append(index)
        cols[v].append(index)
    if any(not ports for ports in rows + cols):
        raise ValueError("An isolated site has a zero permanent; handle it directly.")
    used: set[int] = set()
    groups: list[list[int]] = []
    for ports in rows + cols:
        if len(ports) > 3:
            raise ValueError("The graph must be subcubic.")
        if len(ports) == 3:
            pair = ports[:2]
            assert not used.intersection(pair)
            groups.append(pair)
            used.update(pair)
    groups.extend([index] for index in range(len(edges)) if index not in used)

    row_ports: list[list[int]] = [[] for _ in range(size)]
    col_ports: list[list[int]] = [[] for _ in range(size)]
    middle: list[Pair] = []
    for g, indices in enumerate(groups):
        a, b = 2 * g, 2 * g + 1
        middle.append((a, b))
        group = [edges[index] for index in indices]
        if len(group) == 1:
            u, v, w = group[0]
            port = a if w == 1 else b
            row_ports[u].append(port)
            col_ports[v].append(port)
        else:
            (u, v, w), (x, y, z) = group
            assert w == z == 1
            if u == x:
                row_ports[u].append(a)
                col_ports[v].append(a)
                col_ports[y].append(b)
            else:
                assert v == y
                row_ports[u].append(a)
                row_ports[x].append(b)
                col_ports[v].append(a)

    for ports in row_ports + col_ports:
        assert 1 <= len(ports) <= 2
    first = [tuple(ports) for ports in row_ports if len(ports) == 2]
    last = [tuple(ports) for ports in col_ports if len(ports) == 2]
    return Network(2 * len(middle), [first, middle, last],
                   [ports[0] for ports in row_ports], [ports[0] for ports in col_ports],
                   [len(ports) == 2 for ports in row_ports],
                   [len(ports) == 2 for ports in col_ports])


def selected_transfer(net: Network) -> list[dict[int, int]]:
    """Multiply the three physical layers on every occupied input over Z[sqrt(2)].

    Multiply every layer (including every idle wire) globally by sqrt(2). Read
    back integer weights by dividing out endpoint factors only after propagation.
    """
    for layer in net.layers:
        wires = [wire for gate in layer for wire in gate]
        assert len(wires) == len(set(wires)) and all(0 <= w < net.modes for w in wires)
    assert len(set(net.inputs)) == len(set(net.outputs)) == len(net.inputs)
    result = [{} for _ in net.inputs]
    for u, start in enumerate(net.inputs):
        state = {start: (1, 0)}
        for layer in net.layers:
            # On idle wires the rescaled map is multiplication by sqrt(2).
            next_state = {w: (2 * b, a) for w, (a, b) in state.items()}
            for x, y in layer:
                ax, bx = state.get(x, (0, 0))
                ay, by = state.get(y, (0, 0))
                if ax or bx or ay or by:
                    next_state[x] = (ax + ay, bx + by)
                    next_state[y] = (ax - ay, bx - by)
            state = {w: z for w, z in next_state.items() if z != (0, 0)}
        for v, end in enumerate(net.outputs):
            a, b = state.get(end, (0, 0))
            # sqrt(2)^3 times the target entry is sign * sqrt(2)^(2-f-g).
            missing = 2 - int(net.split[u]) - int(net.merge[v])
            if missing == 1:
                assert a == 0
                normalized = b
            else:
                factor = 2 if missing == 2 else 1
                assert b == 0 and a % factor == 0
                normalized = a // factor
            if normalized:
                result[u][v] = normalized
    return result


def sparse_permanent(rows: list[dict[int, int]]) -> int:
    """Independent exact branching on a minimum-degree row or column."""
    n = len(rows)
    columns = [{} for _ in rows]
    for u, row in enumerate(rows):
        for v, weight in row.items():
            columns[v][u] = weight

    @lru_cache(maxsize=None)
    def visit(active_rows: int, active_cols: int) -> int:
        if active_rows == 0:
            return 1
        best = None
        for transposed, (side, opposite, adj) in enumerate((
            (active_rows, active_cols, rows), (active_cols, active_rows, columns)
        )):
            while side:
                bit = side & -side
                side ^= bit
                index = bit.bit_length() - 1
                choices = [(1 << j, w) for j, w in adj[index].items() if (1 << j) & opposite]
                if not choices:
                    return 0
                if best is None or len(choices) < len(best[2]):
                    best = (transposed, bit, choices)
                    if len(choices) == 1:
                        break
            if best is not None and len(best[2]) == 1:
                break
        transposed, bit, choices = best
        if transposed:
            return sum(w * visit(active_rows ^ b, active_cols ^ bit) for b, w in choices)
        return sum(w * visit(active_rows ^ bit, active_cols ^ b) for b, w in choices)

    return visit((1 << n) - 1, (1 << n) - 1)


def retain_matrix(matrix: list[list[int]]) -> tuple[Network, int, int]:
    size, edges = path_expand(matrix)
    size, edges = subdivide(size, edges)
    if not edges:
        # The zero 1-by-1 input. Two disconnected middle pairs have no
        # transition between the chosen input and output.
        assert matrix == [[0]]
        net = Network(4, [[], [(0, 1), (2, 3)], []], [0], [2], [False], [False])
        assert selected_transfer(net) == [{}]
        return net, 0, 1
    net = compile_layers(size, edges)
    degree = [0] * (2 * size)
    for u, v, _ in edges:
        degree[u] += 1
        degree[size + v] += 1
    assert net.modes == 4 * size - degree.count(1) - degree.count(3)
    assert size + sum(net.split) + sum(net.merge) == 3 * size - degree.count(1)
    actual = selected_transfer(net)
    expected = [{} for _ in range(size)]
    for u, v, weight in edges:
        expected[u][v] = weight
    assert actual == expected
    target = sum(prod(row[j] for row, j in zip(matrix, perm))
                 for perm in itertools.permutations(range(len(matrix))))
    assert sparse_permanent(actual) == target
    exponent = size + sum(net.split) + sum(net.merge)
    return net, target, exponent


def write_network(path: Path, matrix: list[list[int]], net: Network, value: int, exponent: int) -> None:
    path.write_text(json.dumps({
        "matrix": matrix, "modes": net.modes,
        "gate": "[[1,1],[1,-1]]/sqrt(2); ordered 0-based ports; unused wires idle",
        "layers": net.layers, "occupied_inputs": net.inputs,
        "occupied_outputs": net.outputs, "probability_numerator": value**2,
        "probability_power_of_two_denominator": exponent,
    }, indent=2) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="write a checked physical circuit as JSON")
    parser.add_argument("--matrix", type=Path, help="check a small signed matrix supplied as JSON")
    args = parser.parse_args()
    if args.matrix:
        matrix = json.loads(args.matrix.read_text(encoding="utf-8"))
        net, value, exponent = retain_matrix(matrix)
        if args.emit:
            write_network(args.emit, matrix, net, value, exponent)
        print(f"photons={len(net.inputs)}, modes={net.modes}, probability={value**2}/2^{exponent}")
        return
    for x in (-1, 0, 1):
        assert retain_matrix([[x]])[1] == x
    checked = 0
    for values in itertools.product((-1, 0, 1), repeat=4):
        matrix = [list(values[:2]), list(values[2:])]
        retain_matrix(matrix)
        checked += 1
    print(f"All {checked} signed/zero 2-by-2 matrices passed.")
    rng = random.Random(731946)
    examples = [
        [[1, 1, 1], [1, -1, 1], [1, 1, 1]],
        [[1, 1, 1], [1, -1, 0], [1, 1, 1]],
        [[1] * 4 for _ in range(4)],
    ]
    for _ in range(5):
        examples.append([[rng.choice((-1, 0, 1)) for _ in range(4)] for _ in range(4)])
    for i, matrix in enumerate(examples):
        net, value, exponent = retain_matrix(matrix)
        print(f"n={len(matrix)}, permanent={value}, photons={len(net.inputs)}, "
              f"modes={net.modes}, probability={value**2}/2^{exponent}")
        if i == 0 and args.emit:
            write_network(args.emit, matrix, net, value, exponent)
    assert retain_matrix([[1] * 3 for _ in range(3)])[1] == factorial(3)
    print("Compared full selected matrices over Z[sqrt(2)] and their signed perfect-matching sums.")


if __name__ == "__main__":
    main()
