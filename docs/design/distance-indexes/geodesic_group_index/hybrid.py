"""Potential charts with exact repair of uncovered pairs of marked vertices."""

from math import inf

from graded import GradedExposure


class HybridExposure(GradedExposure):
    """Accept feasible potentials, even when some reachable pairs are uncovered.

    A maximal matching in the bipartite residual graph gives a vertex cover
    of at most twice minimum size. Each chosen row or column is repaired by
    one distance-ordered computation over the query's marked vertices.
    """

    _repairs_uncovered = True

    def __init__(self, oracle, potentials, *, cutoff=16):
        super().__init__(oracle, potentials, cutoff=cutoff)
        self.last_residual_pairs = 0
        self.last_matching_size = 0
        self.last_repair_lines = 0

    def _evaluate(self, deltas, gradient):
        total, derivatives = super()._evaluate(deltas, gradient)
        base = self.oracle
        marks = sorted(deltas)
        increments = {v: base._reduce(deltas[v]) for v in marks}
        residual_pairs = []
        selected_rows = set()
        selected_columns = set()
        for u in marks:
            for v in marks:
                if self.owner[u][v] < 0 and base.distance[u][v] != inf:
                    residual_pairs.append((u, v))
                    if u not in selected_rows and v not in selected_columns:
                        selected_rows.add(u)
                        selected_columns.add(v)
        # Every residual edge meets an endpoint of this maximal matching.
        # Assign to the row first so no pair contributes twice.
        rows = {}
        columns = {}
        for u, v in residual_pairs:
            if u in selected_rows:
                rows.setdefault(u, []).append(v)
            else:
                columns.setdefault(v, []).append(u)
        self.last_residual_pairs = len(residual_pairs)
        self.last_matching_size = len(selected_rows)
        self.last_repair_lines = len(rows) + len(columns)
        for source, targets in rows.items():
            total += self._repair_line(source, targets, increments, derivatives, gradient, False)
        for source, targets in columns.items():
            total += self._repair_line(source, targets, increments, derivatives, gradient, True)
        return base._reduce(total), derivatives

    def _repair_line(self, source, targets, delta, derivatives, gradient, transpose):
        base = self.oracle
        d, z, h, reduce = base.distance, base.paths, base.response, base._reduce
        source_distance = {v: d[v][source] if transpose else d[source][v] for v in delta}
        order = sorted((v for v in delta if source_distance[v] != inf),
                       key=source_distance.__getitem__)
        weight = {v: h[v][source] if transpose else h[source][v] for v in targets}
        row = {}
        subtotal = {}
        for v in order:
            if v == source:
                subtotal[v] = 1
            else:
                subtotal[v] = reduce(sum(
                    c * (z[v][u] if transpose else z[u][v])
                    for u, c in row.items()
                    if source_distance[u] + (d[v][u] if transpose else d[u][v]) == source_distance[v]
                ))
            row[v] = reduce(delta[v] * subtotal[v])

        if gradient:
            adjoint = {v: weight.get(v, 0) for v in order}
            for v in reversed(order):
                derivatives[v] = reduce(derivatives[v] + adjoint[v] * subtotal[v])
                factor = reduce(adjoint[v] * delta[v])
                if v != source and factor:
                    for u in order:
                        arc_distance = d[v][u] if transpose else d[u][v]
                        if u != v and source_distance[u] + arc_distance == source_distance[v]:
                            segment = z[v][u] if transpose else z[u][v]
                            adjoint[u] = reduce(adjoint[u] + factor * segment)
        return reduce(sum(weight[v] * row[v] for v in targets))

