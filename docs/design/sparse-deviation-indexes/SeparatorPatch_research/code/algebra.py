"""Exact min-plus boundary summaries used by SeparatorPatch validators.

Finite weights are arbitrary-precision nonnegative Python integers.  Infinity
is represented by math.inf.  Thus no finite floating-point rounding occurs.
The operation counters describe this implementation, not machine timings.
"""

from dataclasses import dataclass
from math import inf
from typing import Hashable, Iterable, Sequence

INF = inf
Weight = int | float
Matrix = tuple[tuple[Weight, ...], ...]


@dataclass
class Stats:
    closure_calls: int = 0
    relaxations: int = 0
    max_boundary: int = 0


def validate_weight(weight: Weight) -> Weight:
    if isinstance(weight, bool):
        raise ValueError("Boolean weights are not supported")
    if isinstance(weight, int) and weight >= 0:
        return weight
    if isinstance(weight, float) and weight == INF:
        return INF
    raise ValueError("Weights must be nonnegative integers or positive infinity")


def closure(matrix: Sequence[Sequence[Weight]], stats: Stats | None = None) -> Matrix:
    """Floyd--Warshall closure, including the empty path on every diagonal."""
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("A linkage matrix must be square")
    out = [[validate_weight(x) for x in row] for row in matrix]
    for i in range(n):
        out[i][i] = 0
    if stats is not None:
        stats.closure_calls += 1
        stats.max_boundary = max(stats.max_boundary, n)
    for k in range(n):
        for i in range(n):
            left = out[i][k]
            if left == INF:
                continue
            for j in range(n):
                if stats is not None:
                    stats.relaxations += 1
                right = out[k][j]
                if right != INF and left + right < out[i][j]:
                    out[i][j] = left + right
    return tuple(tuple(row) for row in out)


@dataclass(frozen=True, slots=True)
class Summary:
    boundary: tuple[Hashable, ...]
    matrix: Matrix

    def __post_init__(self) -> None:
        n = len(self.boundary)
        if len(set(self.boundary)) != n:
            raise ValueError("Boundary labels must be distinct")
        if len(self.matrix) != n or any(len(row) != n for row in self.matrix):
            raise ValueError("Summary dimensions do not match its boundary")

    def distance(self, source: Hashable, target: Hashable) -> Weight:
        return self.matrix[self.boundary.index(source)][self.boundary.index(target)]


def make_summary(
    boundary: Iterable[Hashable],
    arcs: Iterable[tuple[Hashable, Hashable, Weight]] = (),
    stats: Stats | None = None,
) -> Summary:
    labels = tuple(dict.fromkeys(boundary))
    positions = {label: i for i, label in enumerate(labels)}
    matrix: list[list[Weight]] = [[INF] * len(labels) for _ in labels]
    for a, b, weight in arcs:
        weight = validate_weight(weight)
        if a not in positions or b not in positions:
            raise ValueError("Arc endpoint is absent from the summary boundary")
        i, j = positions[a], positions[b]
        matrix[i][j] = min(matrix[i][j], weight)
    return Summary(labels, closure(matrix, stats))


def glue(
    summaries: Iterable[Summary],
    keep: Iterable[Hashable],
    stats: Stats | None = None,
) -> Summary:
    """Union boundary graphs, close exactly, and eliminate unretained ports.

An identical label in two summaries is one shared port. Distinct bag copies
of an original graph vertex must instead be connected by explicit zero arcs.
"""
    summaries = tuple(summaries)
    labels = tuple(dict.fromkeys(x for s in summaries for x in s.boundary))
    kept = tuple(dict.fromkeys(keep))
    positions = {label: i for i, label in enumerate(labels)}
    if any(label not in positions for label in kept):
        raise ValueError("Cannot retain a port not present in the union")
    matrix: list[list[Weight]] = [[INF] * len(labels) for _ in labels]
    for summary in summaries:
        indexes = [positions[label] for label in summary.boundary]
        for i, ui in enumerate(indexes):
            for j, uj in enumerate(indexes):
                matrix[ui][uj] = min(matrix[ui][uj], summary.matrix[i][j])
    closed = closure(matrix, stats)
    indexes = [positions[label] for label in kept]
    return Summary(kept, tuple(tuple(closed[i][j] for j in indexes) for i in indexes))
