"""Geodesic exposure for fixed demands in a directed, positively weighted graph.

Arc.length determines the shortest paths. Arc.weight is a separate field
coefficient multiplied along a path. Distinct parallel arcs count separately.
Pass modulus=None for exact rational arithmetic. No third-party dependencies.
"""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from math import inf


@dataclass(frozen=True)
class Arc:
    u: int
    v: int
    length: int = 1
    weight: int = 1


class GeodesicExposure:
    """Reference implementation using repeated Dijkstra and direct cubic kernels.

    demands[s][t] is the fixed coefficient of the s-to-t path mass. When
    normalize=True, interpret each reachable entry as a traffic volume and
    divide it by the base path mass in the coefficient ring. Every divisor
    with nonzero traffic must be invertible. A prime modulus suffices if
    every such base path mass is nonzero modulo that prime.
    """

    def __init__(self, n, arcs, demands, modulus=None, *, normalize=False):
        self._set_input(n, arcs, demands, modulus)
        adjacency = [[] for _ in range(n)]
        for arc in self.arcs:
            adjacency[arc.u].append(arc)
        self.distance = []
        self.paths = []
        for source in range(n):
            distance, paths = self._single_source(source, adjacency)
            self.distance.append(distance)
            self.paths.append(paths)

        self._set_demands(demands, normalize)
        self.response = self._build_response()

    def _set_input(self, n, arcs, demands, modulus):
        if n < 1 or (modulus is not None and modulus < 2):
            raise ValueError("Require n >= 1 and an optional modulus >= 2.")
        if len(demands) != n or any(len(row) != n for row in demands):
            raise ValueError("Expected a square n-by-n demand matrix.")
        self.n = n
        self.modulus = modulus
        self.arcs = tuple(arcs)
        for arc in self.arcs:
            if not (0 <= arc.u < n and 0 <= arc.v < n):
                raise ValueError("Arc endpoint out of bounds.")
            if not isinstance(arc.length, int) or arc.length <= 0:
                raise ValueError("Arc lengths must be positive integers.")

    def _set_demands(self, demands, normalize):
        reduce, modulus, n = self._reduce, self.modulus, self.n
        self.demand = [[reduce(value) for value in row] for row in demands]
        if normalize:
            for s, row in enumerate(self.demand):
                for t, traffic in enumerate(row):
                    if self.distance[s][t] == inf:
                        row[t] = 0
                    elif traffic:
                        try:
                            mass = self.paths[s][t]
                            inverse = Fraction(1) / mass if modulus is None else pow(mass, -1, modulus)
                        except (ValueError, ZeroDivisionError) as error:
                            raise ValueError(
                                f"Base path mass for ({s}, {t}) is not invertible."
                            ) from error
                        row[t] = reduce(traffic * inverse)
        self.row_mass = [
            reduce(sum(w * z for w, z in zip(row, self.paths[s])))
            for s, row in enumerate(self.demand)
        ]
        self.column_mass = [
            reduce(sum(self.demand[s][t] * self.paths[s][t] for s in range(n)))
            for t in range(n)
        ]
        self.baseline = reduce(sum(self.row_mass))

    def _reduce(self, value):
        return value if self.modulus is None else value % self.modulus

    def _single_source(self, source, adjacency):
        distance = [inf] * self.n
        paths = [0] * self.n
        distance[source] = 0
        paths[source] = 1
        queue = [(0, source)]
        while queue:
            d, u = heappop(queue)
            if d != distance[u]:
                continue
            for arc in adjacency[u]:
                candidate = d + arc.length
                contribution = self._reduce(paths[u] * arc.weight)
                if candidate < distance[arc.v]:
                    distance[arc.v] = candidate
                    paths[arc.v] = contribution
                    heappush(queue, (candidate, arc.v))
                elif candidate == distance[arc.v]:
                    paths[arc.v] = self._reduce(paths[arc.v] + contribution)
        return distance, paths

    def _build_response(self):
        # Two adjoint products. Every equality below has a finite right side.
        n, d, z = self.n, self.distance, self.paths
        outer = [[0] * n for _ in range(n)]
        for s in range(n):
            for j in range(n):
                if d[s][j] != inf:
                    outer[s][j] = self._reduce(sum(
                        self.demand[s][t] * z[j][t] for t in range(n)
                        if d[s][t] != inf and d[s][j] + d[j][t] == d[s][t]
                    ))

        response = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if d[i][j] != inf:
                    response[i][j] = self._reduce(sum(
                        z[s][i] * outer[s][j] for s in range(n)
                        if d[s][j] != inf and d[s][i] + d[i][j] == d[s][j]
                    ))
        return response

    def _check_vertex(self, vertex):
        if not isinstance(vertex, int) or not 0 <= vertex < self.n:
            raise ValueError(f"Invalid vertex {vertex!r}.")

    def weighted_mass(self, deltas):
        """Return total weighted mass after multiplying each marked vertex by 1+delta.

        'deltas' maps distinct vertex IDs to increments. The same multiplier
        applies when the vertex is a path endpoint. The empty walk at s=t
        visits one vertex and receives one multiplier.
        """
        return self._evaluate(deltas, differentiate=False)[0]

    def mass_and_gradient(self, deltas):
        """Return (mass, {v: partial derivative in delta_v}) for every supplied mark."""
        return self._evaluate(deltas, differentiate=True)

    def leave_one_out(self, deltas):
        """Return {v: weighted mass with this one multiplier reset to 1}."""
        mass, gradient = self.mass_and_gradient(deltas)
        return {v: self._reduce(mass - deltas[v] * gradient[v]) for v in deltas}

    def _evaluate(self, deltas, differentiate):
        reduce, d, z = self._reduce, self.distance, self.paths
        active = {}
        for vertex, delta in deltas.items():
            self._check_vertex(vertex)
            if differentiate or reduce(delta):
                active[vertex] = reduce(delta)
        answer = self.baseline
        gradient = dict.fromkeys(active, 0) if differentiate else {}
        for i in active:
            # Increasing distance computes one row of the marked chain kernel.
            targets = sorted((j for j in active if d[i][j] != inf), key=d[i].__getitem__)
            row = {}
            incoming = {}
            for j in targets:
                if i == j:
                    coefficient = active[i]
                else:
                    subtotal = reduce(sum(
                        c * z[h][j] for h, c in row.items()
                        if d[i][h] + d[h][j] == d[i][j]
                    ))
                    coefficient = reduce(active[j] * subtotal)
                    if differentiate:
                        incoming[j] = subtotal
                row[j] = coefficient
                answer += coefficient * self.response[i][j]
            if differentiate:
                # Reverse the row computation. Saving each unscaled subtotal
                # avoids division, including when a multiplier vanishes.
                adjoint = {j: self.response[i][j] for j in targets}
                for j in reversed(targets):
                    if j == i:
                        gradient[i] += adjoint[i]
                        continue
                    gradient[j] += adjoint[j] * incoming[j]
                    factor = reduce(adjoint[j] * active[j])
                    for h in targets:
                        if h != j and d[i][h] + d[h][j] == d[i][j]:
                            adjoint[h] = reduce(adjoint[h] + factor * z[h][j])
        return reduce(answer), {v: reduce(value) for v, value in gradient.items()}

    def group_exposure(self, vertices):
        """Return path mass that meets the group internally, with both endpoints outside.

        With normalize=True and unit arc weights this is (traffic-weighted)
        group betweenness for ordered endpoint pairs, in the chosen field.
        """
        marked = set(vertices)
        avoiding = self.weighted_mass(dict.fromkeys(marked, -1))
        return self._reduce(self._outside_mass(marked) - avoiding)

    def _pair_mass(self, s, t):
        return self.demand[s][t] * self.paths[s][t]

    def _outside_mass(self, marked):
        outside = self.baseline - sum(self.row_mass[i] + self.column_mass[i] for i in marked)
        return outside + sum(self._pair_mass(s, t) for s in marked for t in marked)

    def group_leave_one_out(self, vertices):
        """Return {v: group_exposure(S minus v)} from one reverse pass plus O(k^2) work."""
        marked = set(vertices)
        avoiding, gradient = self.mass_and_gradient(dict.fromkeys(marked, -1))
        return self._group_removals(marked, avoiding, gradient)

    def _group_removals(self, marked, avoiding, gradient):
        exposure = self._outside_mass(marked) - avoiding
        result = {}
        for v in marked:
            # Newly eligible endpoint pairs have v as an endpoint and
            # their other endpoint outside the old group, or equal to v.
            added = self.row_mass[v] + self.column_mass[v] + self._pair_mass(v, v)
            added -= sum(self._pair_mass(v, j) + self._pair_mass(j, v) for j in marked)
            result[v] = self._reduce(exposure + added - gradient[v])
        return result
