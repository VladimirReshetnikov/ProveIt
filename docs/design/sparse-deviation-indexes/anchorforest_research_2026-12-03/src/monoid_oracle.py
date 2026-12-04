"""Static directed tree-path products by centroid decomposition.

``DirectedMonoidPathOracle(n, edges, combine, identity)`` accepts a tree on
``range(n)``.  An edge is ``(u, v, label_uv, label_vu)``; its two directed
labels are independent.  ``path_fold(u, v)`` multiplies the directed edge
labels in path order.  The empty path has value ``identity``.

For constant-size monoid elements with constant-time multiplication, the
construction uses O(n log(n + 1)) time and space.  Each query uses O(1)
table accesses and at most one multiplication.  No group operation or
commutativity is required.  All traversals are iterative, including those
on the original tree, so long paths do not consume Python call-stack depth.

Labels and the identity must be treated as immutable, and ``combine`` must
be a pure associative operation with the supplied two-sided identity.
These algebraic laws are a caller contract, not dynamically verified.
Python arbitrary-precision arithmetic is charged separately from the
operation counts.  Instrumentation mutates counters, never the tree data.

This module implements a standard static-path-query ingredient of
AnchorForest; it makes no novelty claim for centroid decomposition or for
the static O(1)-query bound.  See the paper's Alon--Schieber reference.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from typing import Generic, TypeVar

T = TypeVar("T")


class DirectedMonoidPathOracle(Generic[T]):
    """Preprocess a fixed tree for exact, oriented monoid path queries.

    ``n=0`` is accepted with no edges; it admits no valid vertex queries.
    Invalid graphs raise ``ValueError``.  Invalid query vertices raise
    ``IndexError``.  The constructor does not compare monoid elements.
    """

    def __init__(
        self,
        n: int,
        edges: Iterable[tuple[int, int, T, T]],
        combine: Callable[[T, T], T],
        identity: T,
    ) -> None:
        if not isinstance(n, int) or isinstance(n, bool) or n < 0:
            raise ValueError("n must be a nonnegative integer")
        self.n = n
        self._combine = combine
        self._identity = identity
        self._adj: list[list[tuple[int, T, T]]] = [[] for _ in range(n)]
        edge_count = 0
        for u, v, label_uv, label_vu in edges:
            if not self._valid_vertex(u) or not self._valid_vertex(v):
                raise ValueError("edge endpoint outside range(n)")
            if u == v:
                raise ValueError("a tree cannot have a self-loop")
            self._adj[u].append((v, label_uv, label_vu))
            self._adj[v].append((u, label_vu, label_uv))
            edge_count += 1
        if edge_count != max(0, n - 1):
            raise ValueError("a tree on n vertices must have n - 1 edges")
        if n:
            seen = [False] * n
            seen[0] = True
            stack = [0]
            while stack:
                v = stack.pop()
                for w, _, _ in self._adj[v]:
                    if not seen[w]:
                        seen[w] = True
                        stack.append(w)
            if not all(seen):
                raise ValueError("edges must form a connected tree")

        self._up: list[list[T]] = [[] for _ in range(n)]
        self._down: list[list[T]] = [[] for _ in range(n)]
        self._centroid_parent = [-1] * n
        self._centroid_depth = [0] * n
        self._centroid_children: list[list[int]] = [[] for _ in range(n)]
        self._centroid_root = -1
        self._construction_combine_calls = 0
        self._component_sizes_total = 0
        self._max_centroid_depth = -1
        self._first = [-1] * n
        self._floor_log = [0]
        self._rmq: list[list[int]] = []
        self.reset_query_counters()

        if n:
            self._build_centroid_tables()
            self._build_centroid_lca()

    def _valid_vertex(self, v: object) -> bool:
        return isinstance(v, int) and not isinstance(v, bool) and 0 <= v < self.n

    def _build_product(self, a: T, b: T) -> T:
        self._construction_combine_calls += 1
        return self._combine(a, b)

    def _build_centroid_tables(self) -> None:
        """Find each centroid, then fill that level's two directed tables."""
        blocked = [False] * self.n
        work_parent = [-1] * self.n
        size = [0] * self.n
        largest_child = [0] * self.n
        tasks = [(0, -1, 0)]  # component start, centroid parent, depth
        while tasks:
            start, centroid_parent, depth = tasks.pop()

            # Enumerate this unblocked component and obtain a postorder.
            order: list[int] = []
            work_parent[start] = -1
            stack = [start]
            while stack:
                v = stack.pop()
                order.append(v)
                size[v] = 1
                largest_child[v] = 0
                for w, _, _ in self._adj[v]:
                    if not blocked[w] and w != work_parent[v]:
                        work_parent[w] = v
                        stack.append(w)
            component_size = len(order)
            self._component_sizes_total += component_size
            for v in reversed(order):
                parent = work_parent[v]
                if parent != -1:
                    size[parent] += size[v]
                    largest_child[parent] = max(largest_child[parent], size[v])
            centroid = next(
                v
                for v in order
                if max(largest_child[v], component_size - size[v])
                <= component_size // 2
            )

            self._centroid_parent[centroid] = centroid_parent
            self._centroid_depth[centroid] = depth
            self._max_centroid_depth = max(self._max_centroid_depth, depth)
            if centroid_parent == -1:
                self._centroid_root = centroid
            else:
                self._centroid_children[centroid_parent].append(centroid)

            # For neighbor y of x:
            #   y -> c = label(y,x) * (x -> c)
            #   c -> y = (c -> x) * label(x,y).
            # No reverse label is derived from an inverse.
            products = [(centroid, -1, self._identity, self._identity)]
            while products:
                v, parent, up_product, down_product = products.pop()
                if len(self._up[v]) != depth:
                    raise AssertionError("centroid ancestor table is not packed")
                self._up[v].append(up_product)
                self._down[v].append(down_product)
                for w, label_vw, label_wv in self._adj[v]:
                    if not blocked[w] and w != parent:
                        products.append(
                            (
                                w,
                                v,
                                self._build_product(label_wv, up_product),
                                self._build_product(down_product, label_vw),
                            )
                        )

            blocked[centroid] = True
            for w, _, _ in self._adj[centroid]:
                if not blocked[w]:
                    tasks.append((w, centroid, depth + 1))

    def _build_centroid_lca(self) -> None:
        """Euler tour plus an idempotent minimum-depth sparse table."""
        root = self._centroid_root
        euler = [root]
        self._first[root] = 0
        stack = [(root, 0)]
        while stack:
            v, next_child = stack[-1]
            children = self._centroid_children[v]
            if next_child < len(children):
                w = children[next_child]
                stack[-1] = (v, next_child + 1)
                self._first[w] = len(euler)
                euler.append(w)
                stack.append((w, 0))
            else:
                stack.pop()
                if stack:
                    euler.append(stack[-1][0])

        length = len(euler)
        self._floor_log = [0] * (length + 1)
        for i in range(2, length + 1):
            self._floor_log[i] = self._floor_log[i // 2] + 1
        self._rmq = [euler]
        span = 2
        depth = self._centroid_depth
        while span <= length:
            previous = self._rmq[-1]
            half = span // 2
            row = []
            for i in range(length - span + 1):
                a, b = previous[i], previous[i + half]
                row.append(a if depth[a] <= depth[b] else b)
            self._rmq.append(row)
            span *= 2

    def _lca_centroid(self, u: int, v: int) -> int:
        left, right = self._first[u], self._first[v]
        if left > right:
            left, right = right, left
        level = self._floor_log[right - left + 1]
        a = self._rmq[level][left]
        b = self._rmq[level][right - (1 << level) + 1]
        self._lca_query_count += 1
        self._lca_table_reads += 2
        return a if self._centroid_depth[a] <= self._centroid_depth[b] else b

    def path_fold(self, u: int, v: int) -> T:
        """Return the exact ordered product along the original u-to-v path.

        An empty path returns the identity without a multiplication. Every
        nonempty path uses exactly one multiplication and two RMQ reads.
        """
        if not self._valid_vertex(u) or not self._valid_vertex(v):
            raise IndexError("query vertex outside range(n)")
        self._query_count += 1
        if u == v:
            return self._identity
        centroid = self._lca_centroid(u, v)
        level = self._centroid_depth[centroid]
        self._query_combine_calls += 1
        return self._combine(self._up[u][level], self._down[v][level])

    def reset_query_counters(self) -> None:
        """Reset observation counters; retain all preprocessing counters."""
        self._query_count = 0
        self._query_combine_calls = 0
        self._lca_query_count = 0
        self._lca_table_reads = 0

    def statistics(self) -> dict[str, int]:
        """Return deterministic operation counts and representation sizes.

        ``statistics`` scans stored row lengths and is not a path query.
        The construction count is exactly 2*(component_sizes_total - n).
        """
        return {
            "n": self.n,
            "construction_combine_calls": self._construction_combine_calls,
            "component_sizes_total": self._component_sizes_total,
            "max_centroid_depth": self._max_centroid_depth,
            "product_cells": sum(map(len, self._up)) + sum(map(len, self._down)),
            "rmq_cells": sum(map(len, self._rmq)),
            "query_count": self._query_count,
            "query_combine_calls": self._query_combine_calls,
            "lca_query_count": self._lca_query_count,
            "lca_table_reads": self._lca_table_reads,
        }

