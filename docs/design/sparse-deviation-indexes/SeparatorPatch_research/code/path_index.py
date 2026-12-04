"""SeparatorPatch on a supplied path decomposition.

This is the fast, fully persistent specialization, rather than a validator
that rebuilds a virtual graph.  An augmented immutable AVL tree stores only
currently dirty bags.  Fixed baseline gaps are answered by a disjoint sparse
table over the associative distance-linkage operation.

With b maximum bag size and k current changed arcs, an update or distance
query uses O(b**3 * log(k+2)) arithmetic/comparison operations.  Updates
allocate O(b**2 * log(k+2)) cells.  Shared construction takes
O(N * b**3 * log(N+2)) time and O(N * b**2 * log(N+2)) space for N bags.

Python integers are exact; their bit-operation cost is not constant.  Vertex
IDs must be dense nonnegative integers.  Input arcs have fixed owners and
are indexed by their position in the input.  All old Version handles remain
valid.  No mutable caches participate in queries or updates.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Sequence

from algebra import INF, Matrix, Stats, Weight, closure, validate_weight


@dataclass(frozen=True, slots=True)
class Arc:
    tail: int
    head: int
    owner: int
    weight: Weight


@dataclass
class PathStats:
    matrix: Stats = field(default_factory=Stats)
    avl_visits: int = 0
    nodes_built: int = 0
    static_products: int = 0
    linkage_compositions: int = 0
    leaf_rebuilds: int = 0


@dataclass(frozen=True, slots=True)
class _Node:
    key: int
    weights: tuple[Weight, ...]
    changed: int
    leaf: Matrix
    left: _Node | None
    right: _Node | None
    height: int
    size: int
    deviations: int
    lo: int
    hi: int
    product: Matrix


@dataclass(frozen=True, slots=True)
class Version:
    """An immutable snapshot; its owner prevents mixing independent indexes."""

    owner: object
    root: _Node | None = None

    @property
    def deviations(self) -> int:
        return 0 if self.root is None else self.root.deviations

    @property
    def dirty_bags(self) -> int:
        return 0 if self.root is None else self.root.size


@dataclass(frozen=True, slots=True)
class _Piece:
    lo: int
    hi: int
    product: Matrix


def _height(node: _Node | None) -> int:
    return 0 if node is None else node.height


class PathIndex:
    def __init__(
        self,
        bags: Sequence[Sequence[int]],
        arcs: Iterable[Arc | tuple[int, int, int, Weight]],
        build_stats: PathStats | None = None,
    ) -> None:
        self.bags = tuple(tuple(bag) for bag in bags)
        if not self.bags or any(not bag for bag in self.bags):
            raise ValueError("Supply at least one nonempty bag")
        if any(len(set(bag)) != len(bag) for bag in self.bags):
            raise ValueError("A bag cannot repeat a vertex")
        if any(type(v) is not int or v < 0 for bag in self.bags for v in bag):
            raise ValueError("Vertex IDs must be nonnegative integers")
        self.nbags = len(self.bags)
        self.b = max(map(len, self.bags))
        vertices = {v for bag in self.bags for v in bag}
        if vertices != set(range(max(vertices) + 1)):
            raise ValueError("Vertex IDs must be dense starting at zero")
        self.nvertices = len(vertices)
        homes = [-1] * self.nvertices
        last = [-1] * self.nvertices
        for i, bag in enumerate(self.bags):
            for v in bag:
                if last[v] >= 0 and last[v] != i - 1:
                    raise ValueError("The bags violate running intersection")
                if homes[v] == -1:
                    homes[v] = i
                last[v] = i
        self.homes = tuple(homes)
        self._positions = tuple({v: j for j, v in enumerate(bag)} for bag in self.bags)
        self.arcs = tuple(arc if isinstance(arc, Arc) else Arc(*arc) for arc in arcs)
        owned: list[list[int]] = [[] for _ in self.bags]
        offsets = [0] * len(self.arcs)
        pairs: set[tuple[int, int]] = set()
        for eid, arc in enumerate(self.arcs):
            validate_weight(arc.weight)
            if any(type(x) is not int for x in (arc.tail, arc.head, arc.owner)):
                raise ValueError("Arc endpoints and owners must be integer IDs")
            if not 0 <= arc.owner < self.nbags:
                raise ValueError("An arc has an invalid owner bag")
            positions = self._positions[arc.owner]
            if arc.tail not in positions or arc.head not in positions:
                raise ValueError("An arc's endpoints must belong to its owner bag")
            if (arc.tail, arc.head) in pairs:
                raise ValueError("Parallel supported arcs are outside this interface")
            pairs.add((arc.tail, arc.head))
            offsets[eid] = len(owned[arc.owner])
            owned[arc.owner].append(eid)
        self._owned = tuple(tuple(group) for group in owned)
        self._offsets = tuple(offsets)
        self._base_weights = tuple(
            tuple(self.arcs[eid].weight for eid in group) for group in self._owned
        )
        self._identity = self._make_identity()
        self._base = tuple(
            self._make_leaf(i, self._base_weights[i], build_stats)
            for i in range(self.nbags)
        )
        self._dst = self._build_dst(build_stats)
        self.empty = Version(self)

    def _validate_version(self, version: Version) -> None:
        if not isinstance(version, Version) or version.owner is not self:
            raise ValueError("The version belongs to another index")

    def fork(self, version: Version) -> Version:
        self._validate_version(version)
        return version

    def _make_identity(self) -> Matrix:
        b = self.b
        matrix: list[list[Weight]] = [[INF] * (2 * b) for _ in range(2 * b)]
        for i in range(b):
            matrix[i][i] = matrix[b + i][b + i] = 0
            matrix[i][b + i] = matrix[b + i][i] = 0
        return tuple(tuple(row) for row in matrix)

    def _compose(self, left: Matrix, right: Matrix, stats: PathStats | None) -> Matrix:
        if stats is not None:
            stats.linkage_compositions += 1
        b = self.b
        matrix: list[list[Weight]] = [[INF] * (3 * b) for _ in range(3 * b)]
        for i in range(2 * b):
            for j in range(2 * b):
                matrix[i][j] = left[i][j]
        for i in range(2 * b):
            for j in range(2 * b):
                matrix[b + i][b + j] = min(matrix[b + i][b + j], right[i][j])
        closed = closure(matrix, None if stats is None else stats.matrix)
        keep = tuple(range(b)) + tuple(range(2 * b, 3 * b))
        return tuple(tuple(closed[i][j] for j in keep) for i in keep)

    def _make_leaf(
        self, key: int, weights: tuple[Weight, ...], stats: PathStats | None
    ) -> Matrix:
        if stats is not None:
            stats.leaf_rebuilds += 1
        b = self.b
        matrix: list[list[Weight]] = [[INF] * (2 * b) for _ in range(2 * b)]
        left_positions = self._positions[key]
        # The last step ends in a dummy copy of the final bag.  It includes
        # the final bag's owned arcs, which would otherwise be omitted.
        right_positions = self._positions[min(key + 1, self.nbags - 1)]
        for v, i in left_positions.items():
            if v in right_positions:
                j = right_positions[v]
                matrix[i][b + j] = matrix[b + j][i] = 0
        for eid, weight in zip(self._owned[key], weights):
            arc = self.arcs[eid]
            i, j = left_positions[arc.tail], left_positions[arc.head]
            matrix[i][j] = min(matrix[i][j], weight)
        return closure(matrix, None if stats is None else stats.matrix)

    def _build_dst(self, stats: PathStats | None) -> tuple[tuple[Matrix, ...], ...]:
        rows: list[tuple[Matrix, ...]] = []
        n = self.nbags
        for level in range((n - 1).bit_length()):
            half = 1 << level
            row = list(self._base)
            for start in range(0, n, 2 * half):
                middle = min(start + half, n)
                end = min(start + 2 * half, n)
                for i in range(middle - 2, start - 1, -1):
                    row[i] = self._compose(self._base[i], row[i + 1], stats)
                for i in range(middle + 1, end):
                    row[i] = self._compose(row[i - 1], self._base[i], stats)
            rows.append(tuple(row))
        return tuple(rows)

    def _static_product(self, lo: int, stop: int, stats: PathStats | None) -> Matrix:
        if stats is not None:
            stats.static_products += 1
        if lo == stop:
            return self._identity
        if stop == lo + 1:
            return self._base[lo]
        level = (lo ^ (stop - 1)).bit_length() - 1
        return self._compose(self._dst[level][lo], self._dst[level][stop - 1], stats)

    def _join_piece(
        self, left: _Piece | None, right: _Piece | None, stats: PathStats | None
    ) -> _Piece | None:
        if left is None:
            return right
        if right is None:
            return left
        assert left.hi < right.lo
        product = left.product
        if left.hi + 1 < right.lo:
            gap = self._static_product(left.hi + 1, right.lo, stats)
            product = self._compose(product, gap, stats)
        product = self._compose(product, right.product, stats)
        return _Piece(left.lo, right.hi, product)

    def _node(
        self,
        key: int,
        weights: tuple[Weight, ...],
        changed: int,
        leaf: Matrix,
        left: _Node | None,
        right: _Node | None,
        stats: PathStats | None,
    ) -> _Node:
        if stats is not None:
            stats.nodes_built += 1
        lp = None if left is None else _Piece(left.lo, left.hi, left.product)
        rp = None if right is None else _Piece(right.lo, right.hi, right.product)
        product = self._join_piece(self._join_piece(lp, _Piece(key, key, leaf), stats), rp, stats)
        assert product is not None
        return _Node(
            key, weights, changed, leaf, left, right,
            1 + max(_height(left), _height(right)),
            1 + (0 if left is None else left.size) + (0 if right is None else right.size),
            changed + (0 if left is None else left.deviations)
            + (0 if right is None else right.deviations),
            product.lo, product.hi, product.product,
        )

    def _copy(
        self, source: _Node, left: _Node | None, right: _Node | None,
        stats: PathStats | None,
    ) -> _Node:
        return self._node(source.key, source.weights, source.changed, source.leaf,
                          left, right, stats)

    def _rotate_left(self, node: _Node, stats: PathStats | None) -> _Node:
        right = node.right
        assert right is not None
        new_left = self._copy(node, node.left, right.left, stats)
        return self._copy(right, new_left, right.right, stats)

    def _rotate_right(self, node: _Node, stats: PathStats | None) -> _Node:
        left = node.left
        assert left is not None
        new_right = self._copy(node, left.right, node.right, stats)
        return self._copy(left, left.left, new_right, stats)

    def _balance(self, node: _Node, stats: PathStats | None) -> _Node:
        delta = _height(node.left) - _height(node.right)
        if delta > 1:
            assert node.left is not None
            if _height(node.left.left) < _height(node.left.right):
                node = self._copy(node, self._rotate_left(node.left, stats), node.right, stats)
            return self._rotate_right(node, stats)
        if delta < -1:
            assert node.right is not None
            if _height(node.right.right) < _height(node.right.left):
                node = self._copy(node, node.left, self._rotate_right(node.right, stats), stats)
            return self._rotate_left(node, stats)
        return node

    def _find(self, node: _Node | None, key: int, stats: PathStats | None) -> _Node | None:
        while node is not None:
            if stats is not None:
                stats.avl_visits += 1
            if key == node.key:
                return node
            node = node.left if key < node.key else node.right
        return None

    def _set(
        self, node: _Node | None, key: int, weights: tuple[Weight, ...], changed: int,
        leaf: Matrix, stats: PathStats | None,
    ) -> _Node:
        if node is None:
            return self._node(key, weights, changed, leaf, None, None, stats)
        if stats is not None:
            stats.avl_visits += 1
        if key == node.key:
            return self._node(key, weights, changed, leaf, node.left, node.right, stats)
        if key < node.key:
            node = self._copy(node, self._set(node.left, key, weights, changed, leaf, stats),
                              node.right, stats)
        else:
            node = self._copy(node, node.left,
                              self._set(node.right, key, weights, changed, leaf, stats), stats)
        return self._balance(node, stats)

    def _delete(self, node: _Node | None, key: int, stats: PathStats | None) -> _Node | None:
        if node is None:
            return None
        if stats is not None:
            stats.avl_visits += 1
        if key < node.key:
            node = self._copy(node, self._delete(node.left, key, stats), node.right, stats)
        elif key > node.key:
            node = self._copy(node, node.left, self._delete(node.right, key, stats), stats)
        else:
            if node.left is None:
                return node.right
            if node.right is None:
                return node.left
            successor = node.right
            while successor.left is not None:
                if stats is not None:
                    stats.avl_visits += 1
                successor = successor.left
            node = self._node(successor.key, successor.weights, successor.changed,
                              successor.leaf, node.left,
                              self._delete(node.right, successor.key, stats), stats)
        return self._balance(node, stats)

    def set_weight(
        self, version: Version, arc_id: int, weight: Weight,
        stats: PathStats | None = None,
    ) -> Version:
        self._validate_version(version)
        validate_weight(weight)
        if type(arc_id) is not int or not 0 <= arc_id < len(self.arcs):
            raise ValueError("Invalid arc ID")
        key = self.arcs[arc_id].owner
        existing = self._find(version.root, key, stats)
        weights = self._base_weights[key] if existing is None else existing.weights
        offset = self._offsets[arc_id]
        if weights[offset] == weight:
            return version
        edited = list(weights)
        edited[offset] = weight
        replacement = tuple(edited)
        changed = sum(a != b for a, b in zip(replacement, self._base_weights[key]))
        if changed == 0:
            return Version(self, self._delete(version.root, key, stats))
        leaf = self._make_leaf(key, replacement, stats)
        return Version(self, self._set(version.root, key, replacement, changed, leaf, stats))

    # The paper names the abstract operation "assign".  Keep both spellings
    # as the same implementation so its executable example runs verbatim.
    assign = set_weight

    def restore(
        self, version: Version, arc_id: int, stats: PathStats | None = None
    ) -> Version:
        if type(arc_id) is not int or not 0 <= arc_id < len(self.arcs):
            raise ValueError("Invalid arc ID")
        return self.set_weight(version, arc_id, self.arcs[arc_id].weight, stats)

    def _range_piece(
        self, node: _Node | None, lo: int, stop: int, stats: PathStats | None
    ) -> _Piece | None:
        if node is None:
            return None
        if stats is not None:
            stats.avl_visits += 1
        if node.hi < lo or node.lo >= stop:
            return None
        if lo <= node.lo and node.hi < stop:
            return _Piece(node.lo, node.hi, node.product)
        left = self._range_piece(node.left, lo, stop, stats)
        middle = _Piece(node.key, node.key, node.leaf) if lo <= node.key < stop else None
        right = self._range_piece(node.right, lo, stop, stats)
        return self._join_piece(self._join_piece(left, middle, stats), right, stats)

    def range_product(
        self, version: Version, lo: int, stop: int, stats: PathStats | None = None
    ) -> Matrix:
        """Product of bag steps [lo,stop), including untouched baseline gaps."""
        self._validate_version(version)
        if type(lo) is not int or type(stop) is not int or not 0 <= lo <= stop <= self.nbags:
            raise ValueError("Invalid half-open bag-step interval")
        if lo == stop:
            return self._identity
        piece = self._range_piece(version.root, lo, stop, stats)
        if piece is None:
            return self._static_product(lo, stop, stats)
        product = piece.product
        if lo < piece.lo:
            product = self._compose(self._static_product(lo, piece.lo, stats), product, stats)
        if piece.hi + 1 < stop:
            product = self._compose(product, self._static_product(piece.hi + 1, stop, stats), stats)
        return product

    def distance(
        self, version: Version, source: int, target: int, stats: PathStats | None = None
    ) -> Weight:
        self._validate_version(version)
        if (type(source) is not int or type(target) is not int
                or not 0 <= source < self.nvertices or not 0 <= target < self.nvertices):
            raise ValueError("Invalid query vertex")
        if source == target:
            return 0
        source_home, target_home = self.homes[source], self.homes[target]
        lo, hi = sorted((source_home, target_home))
        prefix = self.range_product(version, 0, lo, stats)
        corridor = self.range_product(version, lo, hi, stats)
        suffix = self.range_product(version, hi, self.nbags, stats)
        b = self.b
        matrix = [list(row) for row in corridor]
        for i in range(b):
            for j in range(b):
                matrix[i][j] = min(matrix[i][j], prefix[b + i][b + j])
                matrix[b + i][b + j] = min(matrix[b + i][b + j], suffix[i][j])
        full = closure(matrix, None if stats is None else stats.matrix)
        s = self._positions[source_home][source] + (0 if source_home == lo else b)
        t = self._positions[target_home][target] + (0 if target_home == lo else b)
        return full[s][t]

    def materialize_weights(self, version: Version) -> tuple[Weight, ...]:
        """Linear-time diagnostic export; not part of the fast query interface."""
        self._validate_version(version)
        out = [arc.weight for arc in self.arcs]
        stack = [version.root] if version.root is not None else []
        while stack:
            node = stack.pop()
            for eid, weight in zip(self._owned[node.key], node.weights):
                out[eid] = weight
            if node.left is not None:
                stack.append(node.left)
            if node.right is not None:
                stack.append(node.right)
        return tuple(out)

    def check_invariants(self, version: Version) -> None:
        """Diagnostic traversal of all dirty bags; excluded from operation costs."""
        self._validate_version(version)

        def visit(node: _Node | None) -> None:
            if node is None:
                return
            visit(node.left)
            visit(node.right)
            assert abs(_height(node.left) - _height(node.right)) <= 1
            assert node.height == 1 + max(_height(node.left), _height(node.right))
            assert node.left is None or node.left.hi < node.key
            assert node.right is None or node.key < node.right.lo
            assert node.changed == sum(a != b for a, b in zip(node.weights, self._base_weights[node.key]))
            assert node.changed > 0
            rebuilt = self._node(node.key, node.weights, node.changed, node.leaf,
                                 node.left, node.right, None)
            assert rebuilt == node

        visit(version.root)
