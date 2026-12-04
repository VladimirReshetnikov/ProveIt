"""Static ordered path products without inverses, using centroid decomposition.

``StaticMonoidPathOracle(n, edges, op, identity)`` accepts a nonempty tree on
vertices ``0, ..., n-1``.  Each edge is ``(u, v, label_uv, label_vu)``: the two
directions may have unrelated labels.  ``path_product(u, v)`` combines labels
in the order in which the unique path is traversed.  The empty path has value
``identity``.  ``op`` must be associative and have this two-sided identity;
neither commutativity, cancellation, nor invertibility is assumed.  Labels,
the identity, and returned values must be immutable; ``op`` must not mutate
its arguments.  The implementation cannot verify these algebraic promises.

Construction and proof of the bounds
------------------------------------
Remove a centroid c from each current component, recursively decomposing the
remaining components.  Every child component contains at most half as many
vertices.  Consequently there are at most floor(log2(n)) + 1 centroid levels.
Every original vertex v belongs to one component at each of its levels.  At
that level we store both P(c,v) and P(v,c), in arrays indexed by the centroid
depth.  A component of s vertices is traversed a constant number of times;
forming the two path tables uses exactly 2(s-1) monoid operations.  Across
one decomposition depth, components are disjoint, so the total work and
stored monoid elements are O(n) per depth and O(n log(n+1)) overall.  Scans of
blocked neighbors obey the same bound: each original adjacency entry is
scanned only a constant number of times per level at which its endpoint
survives.  Traversals are iterative, so even an n-vertex line is supported
without a recursion limit depending on n.

The centroid-parent edges form another static tree on the same vertex IDs.
We use StaticTree's Euler-tour sparse-table RMQ on this centroid tree.  Its
construction takes O(n log(n+1)) time and words and its LCA operation takes
O(1) word operations.  This dependency uses only unit integer edge weights;
it does not apply any additive operation to the user's labels.

For a query u,v, let c be their LCA in the centroid tree.  Either one endpoint
is c, or u and v are in distinct components of the original tree after c was
removed.  Thus c lies on the ORIGINAL tree's u-to-v path, and

    P(u,v) = op(P(u,c), P(c,v)).

Two table accesses and exactly one call to op finish the query.  This is
O(1) query time when monoid values, operations, and word accesses have unit
cost.  For general monoid operation cost C and value size S, preprocessing
uses O(n log(n+1)) word operations plus O(n log(n+1)) calls to op, stores
O(n log(n+1)) words and monoid values, and each query uses one op.  Python
arbitrary-precision arithmetic or growing string values have their usual
additional costs.  The implementation is a static baseline oracle; it is
not the full dynamic-forest monoid backend.
"""

from __future__ import annotations

from typing import Callable, Generic, Iterable, TypeVar

from deviation_forest import StaticTree


M = TypeVar("M")


class StaticMonoidPathOracle(Generic[M]):
    """Immutable baseline path index for arbitrary oriented monoid labels.

    Example with string concatenation (whose actual cost is not unit):

        >>> tree = StaticMonoidPathOracle(
        ...     3, [(0, 1, "a", "A"), (1, 2, "b", "B")],
        ...     lambda x, y: x + y, "")
        >>> tree.path_product(0, 2), tree.path_product(2, 0)
        ('ab', 'BA')
    """

    def __init__(
        self,
        n: int,
        edges: Iterable[tuple[int, int, M, M]],
        op: Callable[[M, M], M],
        identity: M,
    ):
        if not isinstance(n, int) or n < 1:
            raise ValueError("a nonempty tree is required")
        if not callable(op):
            raise TypeError("op must be callable")

        adjacency: list[list[tuple[int, M, M]]] = [[] for _ in range(n)]
        edge_count = 0
        for u, v, uv, vu in edges:
            if not (
                isinstance(u, int)
                and isinstance(v, int)
                and 0 <= u < n
                and 0 <= v < n
                and u != v
            ):
                raise ValueError("invalid tree edge endpoints")
            adjacency[u].append((v, uv, vu))
            adjacency[v].append((u, vu, uv))
            edge_count += 1
        if edge_count != n - 1:
            raise ValueError("the baseline must have n-1 edges")

        # Connectivity plus exactly n-1 non-loop edges implies a tree,
        # including rejection of disconnected cyclic or parallel-edge input.
        seen = [False] * n
        seen[0] = True
        stack = [0]
        reached = 0
        while stack:
            v = stack.pop()
            reached += 1
            for w, _, _ in adjacency[v]:
                if not seen[w]:
                    seen[w] = True
                    stack.append(w)
        if reached != n:
            raise ValueError("the baseline is disconnected")

        from_centroid: list[list[M]] = [[] for _ in range(n)]
        to_centroid: list[list[M]] = [[] for _ in range(n)]
        centroid_parent = [-1] * n
        centroid_depth = [-1] * n
        component_size = [0] * n
        blocked = [False] * n
        dfs_parent = [-1] * n
        subtree_size = [0] * n
        centroid_edges = []
        centroid_root = None
        construction_operations = 0
        # A job names a surviving component by one of its vertices, together
        # with its parent centroid and the depth at which it is processed.
        jobs = [(0, -1, 0)]
        while jobs:
            start, decomposition_parent, level = jobs.pop()
            order = []
            dfs_parent[start] = -1
            stack = [start]
            while stack:
                v = stack.pop()
                order.append(v)
                subtree_size[v] = 1
                for w, _, _ in adjacency[v]:
                    if blocked[w] or w == dfs_parent[v]:
                        continue
                    dfs_parent[w] = v
                    stack.append(w)
            for v in reversed(order):
                parent = dfs_parent[v]
                if parent != -1:
                    subtree_size[parent] += subtree_size[v]

            size = len(order)
            centroid = None
            for v in order:
                largest = size - subtree_size[v]
                for w, _, _ in adjacency[v]:
                    if not blocked[w] and dfs_parent[w] == v:
                        largest = max(largest, subtree_size[w])
                if 2 * largest <= size:
                    centroid = v
                    break
            if centroid is None:
                raise AssertionError("a nonempty tree must have a centroid")

            if decomposition_parent == -1:
                centroid_root = centroid
                centroid_parent[centroid] = centroid
            else:
                centroid_parent[centroid] = decomposition_parent
                centroid_edges.append((decomposition_parent, centroid, 1))
            centroid_depth[centroid] = level
            component_size[centroid] = size

            # forward = P(centroid,v), backward = P(v,centroid).
            products = [(centroid, -1, identity, identity)]
            while products:
                v, parent, forward, backward = products.pop()
                if len(from_centroid[v]) != level:
                    raise AssertionError("centroid levels must be consecutive")
                from_centroid[v].append(forward)
                to_centroid[v].append(backward)
                for w, vw, wv in adjacency[v]:
                    if blocked[w] or w == parent:
                        continue
                    products.append((w, v, op(forward, vw), op(wv, backward)))
                    construction_operations += 2

            blocked[centroid] = True
            for w, _, _ in adjacency[centroid]:
                if not blocked[w]:
                    jobs.append((w, centroid, level + 1))

        self.n = n
        self.op = op
        self.identity = identity
        self.centroid_root = centroid_root
        self.centroid_parent = tuple(centroid_parent)
        self.centroid_depth = tuple(centroid_depth)
        self.component_size = tuple(component_size)
        self.from_centroid = tuple(tuple(row) for row in from_centroid)
        self.to_centroid = tuple(tuple(row) for row in to_centroid)
        self._centroid_tree = StaticTree(n, centroid_edges, root=centroid_root)
        self.construction_operations = construction_operations

    def _validate_vertices(self, u: int, v: int) -> None:
        if not (
            isinstance(u, int)
            and isinstance(v, int)
            and 0 <= u < self.n
            and 0 <= v < self.n
        ):
            raise ValueError("vertex outside the baseline tree")

    def separator(self, u: int, v: int) -> int:
        """Return the centroid-tree LCA, which lies on the original u-v path."""
        self._validate_vertices(u, v)
        return self._centroid_tree.lca(u, v)

    def path_product(self, u: int, v: int) -> M:
        """Return the ordered u-to-v product with exactly one monoid operation."""
        centroid = self.separator(u, v)
        level = self.centroid_depth[centroid]
        return self.op(self.to_centroid[u][level], self.from_centroid[v][level])

    def size_report(self) -> dict[str, int]:
        """Structural counts, independent of the byte size of monoid elements."""
        pairs = sum(len(row) for row in self.from_centroid)
        return {
            "vertices": self.n,
            "centroid_levels": max(self.centroid_depth) + 1,
            "path_table_pairs": pairs,
            "stored_monoid_elements": 2 * pairs,
            "centroid_rmq_entries": sum(len(row) for row in self._centroid_tree.rmq),
            "construction_monoid_operations": self.construction_operations,
        }
