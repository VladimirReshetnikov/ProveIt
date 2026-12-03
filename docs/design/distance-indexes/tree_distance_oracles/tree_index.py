"""Exact indexed-pair distances in Cartesian products of weighted trees.

TreeProductIndex exposes the factorization and its sparse residual for inspection.
The reference evaluates each requested coarse entry by a sparse integer dot product.
Only the paper's asymptotic query bound uses the imported thin-product oracle.
"""

from collections import defaultdict
from math import comb


def _valid_vertex(vertex, order):
    return isinstance(vertex, int) and 0 <= vertex < order


class _Tree:
    """Root distances and binary-lifting LCA in one explicitly supplied tree."""

    def __init__(self, edges):
        edges = list(edges)
        self.order = len(edges) + 1
        self.neighbors = [[] for _ in range(self.order)]
        for u, v, weight in edges:
            if not _valid_vertex(u, self.order) or not _valid_vertex(v, self.order):
                raise ValueError("tree vertices must be numbered from 0 through len(edges)")
            if not isinstance(weight, int) or weight < 0 or u == v:
                raise ValueError("edges require distinct vertices and nonnegative integer weights")
            self.neighbors[u].append((v, weight))
            self.neighbors[v].append((u, weight))

        parent = [-1] * self.order
        parent[0] = 0
        self.depth = [0] * self.order
        self.root_distance = [0] * self.order
        stack = [0]
        while stack:
            u = stack.pop()
            for v, weight in self.neighbors[u]:
                if parent[v] >= 0:
                    continue
                parent[v] = u
                self.depth[v] = self.depth[u] + 1
                self.root_distance[v] = self.root_distance[u] + weight
                stack.append(v)
        # A connected undirected multigraph with n-1 edges is a tree.
        if any(p < 0 for p in parent):
            raise ValueError("each coordinate must be a connected tree")
        self.ancestors = [parent]
        for _ in range(1, max(self.depth).bit_length()):
            prev = self.ancestors[-1]
            self.ancestors.append([prev[prev[u]] for u in range(self.order)])

    def distance(self, u, v):
        total = self.root_distance[u] + self.root_distance[v]
        if self.depth[u] < self.depth[v]:
            u, v = v, u
        difference = self.depth[u] - self.depth[v]
        for bit in range(difference.bit_length()):
            if difference & (1 << bit):
                u = self.ancestors[bit][u]
        if u != v:
            for jump in reversed(self.ancestors):
                if jump[u] != jump[v]:
                    u, v = jump[u], jump[v]
            u = self.ancestors[0][u]
        return total - 2 * self.root_distance[u]


class TreeProductIndex:
    """Build a static two-catalog index.

    trees[k] lists triples (u, v, weight) for factor k. Its vertices are
    0..len(trees[k]), and an empty edge list is a singleton. Each row of
    left or right supplies one vertex per factor. Repeated rows are allowed.
    leaf_limit bounds total catalog occurrences in a stopped component.
    The result is the sum of coordinate distances raised to the fixed positive
    integer power. For powers above one the index returns the integer sum
    before taking any optional root.
    """

    def __init__(self, trees, left, right, leaf_limit, power=1):
        if not isinstance(leaf_limit, int) or leaf_limit < 1:
            raise ValueError("leaf_limit must be a positive integer")
        if not isinstance(power, int) or power < 1:
            raise ValueError("power must be a positive integer")
        self.power = power
        self._binomial = [comb(power, a) for a in range(power + 1)]
        self._cluster_width = 2 if power == 1 else 2 * (power + 1)
        self.leaf_limit = leaf_limit
        self.trees = tuple(_Tree(edges) for edges in trees)
        self.left = tuple(tuple(point) for point in left)
        self.right = tuple(tuple(point) for point in right)
        for catalog in (self.left, self.right):
            for point in catalog:
                if len(point) != len(self.trees):
                    raise ValueError("a catalog row must have one vertex per factor")
                if any(not _valid_vertex(v, tree.order) for v, tree in zip(point, self.trees)):
                    raise ValueError("coordinate value outside its tree")

        self.left_features = [{} for _ in self.left]
        self.right_features = [{} for _ in self.right]
        self.width = 0
        self._residual = defaultdict(int)
        self._events = 0
        for k, tree in enumerate(self.trees):
            self._factor(k, tree)
        self._residual = {ij: value for ij, value in self._residual.items() if value}
        self.stats = dict(
            width=self.width,
            heavy_clusters=self.width // self._cluster_width,
            correction_events=self._events,
            nonzero_corrections=len(self._residual),
        )

    def _factor(self, k, tree):
        left_at = [[] for _ in range(tree.order)]
        right_at = [[] for _ in range(tree.order)]
        for i, point in enumerate(self.left):
            left_at[point[k]].append(i)
        for j, point in enumerate(self.right):
            right_at[point[k]].append(j)

        removed = set()
        pending = [(0, None)]
        while pending:
            seed, previous_center = pending.pop()
            nodes = [seed]
            parent = {seed: None}
            for u in nodes:
                for v, _ in tree.neighbors[u]:
                    if v != parent[u] and v not in removed:
                        parent[v] = u
                        nodes.append(v)
            mass = {u: len(left_at[u]) + len(right_at[u]) for u in nodes}
            for u in reversed(nodes[1:]):
                mass[parent[u]] += mass[u]
            total = mass[seed]
            if total <= self.leaf_limit:
                self._stopped_component(tree, nodes, left_at, right_at, previous_center)
                continue

            # Walk to the unique rooted child containing a strict majority.
            center = seed
            while True:
                child = next((v for v, _ in tree.neighbors[center]
                              if parent.get(v) == center and 2 * mass[v] > total), None)
                if child is None:
                    break
                center = child

            first = self.width
            self.width += self._cluster_width
            for u in nodes:
                if not left_at[u] and not right_at[u]:
                    continue
                here = tree.distance(u, center)
                inherited = tree.distance(u, previous_center) if previous_center is not None else None
                left_terms, right_terms = self._terms(first, here, inherited)
                for i in left_at[u]:
                    self.left_features[i].update(left_terms)
                for j in right_at[u]:
                    self.right_features[j].update(right_terms)

            removed.add(center)
            for v, _ in tree.neighbors[center]:
                if v not in removed:
                    pending.append((v, center))

    def _terms(self, first, here, previous):
        if self.power == 1:
            delta = here - (0 if previous is None else previous)
            left, right = {first + 1: 1}, {first: 1}
            if delta:
                left[first] = right[first + 1] = delta
            return left, right

        # Expand (a+b)^p at the current center and subtract the expansion at
        # its parent center. The root has no parent expansion.
        left, right = {}, {}
        for shift, distance, sign in ((0, here, 1), (self.power + 1, previous, -1)):
            if distance is None:
                continue
            powers = [1]
            for _ in range(self.power):
                powers.append(powers[-1] * distance)
            for a, coefficient in enumerate(self._binomial):
                column = first + shift + a
                if powers[a]:
                    left[column] = sign * coefficient * powers[a]
                if powers[self.power - a]:
                    right[column] = powers[self.power - a]
        return left, right

    def _stopped_component(self, tree, nodes, left_at, right_at, previous_center):
        left_rows, right_rows = [], []
        for u in nodes:
            if not left_at[u] and not right_at[u]:
                continue
            inherited = tree.distance(u, previous_center) if previous_center is not None else 0
            left_rows.extend((i, u, inherited) for i in left_at[u])
            right_rows.extend((j, u, inherited) for j in right_at[u])
        self._events += len(left_rows) * len(right_rows)
        for i, u, from_left in left_rows:
            for j, v, from_right in right_rows:
                residual = tree.distance(u, v) ** self.power - (from_left + from_right) ** self.power
                if residual:
                    self._residual[i, j] += residual

    def _check_ids(self, i, j):
        if not _valid_vertex(i, len(self.left)) or not _valid_vertex(j, len(self.right)):
            raise IndexError("catalog row index out of range")

    def coarse(self, i, j):
        """Evaluate the coarse entry from the stored integer features."""
        self._check_ids(i, j)
        a, b = self.left_features[i], self.right_features[j]
        if len(a) > len(b):
            a, b = b, a
        return sum(value * b.get(t, 0) for t, value in a.items())

    def correction(self, i, j):
        """Retrieve the signed, already aggregated sparse correction."""
        self._check_ids(i, j)
        return self._residual.get((i, j), 0)

    def residual_entries(self):
        """Iterate over ((left_id, right_id), value) for nonzero corrections."""
        return iter(self._residual.items())

    def query(self, i, j):
        return self.coarse(i, j) + self.correction(i, j)

    def direct(self, i, j):
        """Coordinate scan for independent comparison with the factorization."""
        self._check_ids(i, j)
        return sum(tree.distance(u, v) ** self.power
                   for tree, u, v in zip(self.trees, self.left[i], self.right[j]))
