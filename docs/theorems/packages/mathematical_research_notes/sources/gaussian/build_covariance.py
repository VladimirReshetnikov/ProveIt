"""Construct the theorem's stationary covariance from an arc-weight matrix.

Input entries should be rational numbers in [0,1]. The result consists of
marks, a dictionary of nonnegative-lag covariances (unlisted lags are zero),
the cyclic attenuation, and the abstract weighted graph on the ordered marks.
Only Python's standard library is needed.
"""
from fractions import Fraction
from math import isqrt

PORT_EDGES = ((0, 5), (0, 7), (1, 5), (1, 9), (2, 8), (2, 9),
              (3, 5), (3, 6), (3, 8), (4, 6), (4, 7), (4, 8))


def golomb_ruler(n):
    p = max(3, n)
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return [2*p*i + i*i % p for i in range(n)]


def transpose(graph):
    result = [{} for row in graph]
    for source, row in enumerate(graph):
        for target, weight in row.items():
            result[target][source] = weight
    return result


def cap_outdegrees(graph):
    # Reverse of the in-split. The old vertex is the new unique entrance.
    i = 0
    while i < len(graph):
        if len(graph[i]) > 3:
            a, b = len(graph), len(graph) + 1
            outgoing = list(graph[i].items())
            graph[i] = {a: 1, b: 1}
            left = dict(outgoing[:2])
            right = dict(outgoing[2:])
            left[b] = right[a] = 1
            graph.extend((left, right))
        i += 1
    return graph


def construct(x):
    m = len(x)
    if m < 3 or any(len(row) != m for row in x):
        raise ValueError("a square matrix of order at least three is required")
    arcs = [{j: Fraction(value) for j, value in enumerate(row) if j != i}
            for i, row in enumerate(x)]
    if any(not 0 <= weight <= 1 for row in arcs for weight in row.values()):
        raise ValueError("off-diagonal arc weights must lie in [0,1]")
    arcs = cap_outdegrees(transpose(cap_outdegrees(transpose(arcs))))
    incoming = transpose(arcs)
    colors = []
    edges = []

    def vertex(color):
        colors.append(color)
        return len(colors)-1

    def endpoint(ids, port_color):
        ordered = sorted(ids)
        if len(ordered) <= 2:
            node = vertex(port_color)
            return node, {j: (node, 1) for j in ordered}
        assert len(ordered) == 3
        nodes = [vertex(port_color if i < 5 else 1-port_color) for i in range(10)]
        edges.extend((nodes[u], nodes[v], 1) for u, v in PORT_EDGES)
        return nodes[6], {j: (nodes[i], 2 if i == 1 else 1)
                          for i, j in enumerate(ordered)}

    in_ports, out_ports = [], []
    for i in range(len(arcs)):
        first, ins = endpoint(incoming[i], 0)
        last, outs = endpoint(arcs[i], 1)
        in_ports.append(ins)
        out_ports.append(outs)
        middle = vertex(1-colors[first])
        edges.append((first, middle, 1))
        if colors[middle] == colors[last]:
            another = vertex(1-colors[middle])
            edges.append((middle, another, 1))
            middle = another
        edges.append((middle, last, 1))
    for i, row in enumerate(arcs):
        for j, weight in row.items():
            tail, tail_divisor = out_ports[i][j]
            head, head_divisor = in_ports[j][i]
            edges.append((tail, head, Fraction(weight, tail_divisor*head_divisor)))

    ordered_vertices = sorted(range(len(colors)), key=colors.__getitem__)
    position = {v: i for i, v in enumerate(ordered_vertices)}
    n = len(colors)
    marks = golomb_ruler(n)
    lags = {0: Fraction(1)}
    graph = [{} for _ in marks]
    for u, v, weight in edges:
        assert colors[u] != colors[v]
        a, b = position[u], position[v]
        d = abs(marks[b] - marks[a])
        assert d not in lags
        lags[d] = Fraction(weight, 16 * 4**d)
        graph[a][b] = graph[b][a] = weight
    assert max(map(len, graph)) <= 3
    cycle_length = 2*sum(t if colors[v] else -t
                         for t, v in zip(marks, ordered_vertices))
    attenuation = Fraction(1, 16**n * 4**cycle_length)
    return marks, lags, attenuation, graph
