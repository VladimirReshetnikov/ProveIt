"""DeviationForest: an exact sum-augmented sparse dynamic forest.

The baseline is an immutable weighted tree.  The mutable overlay records only
edges whose presence or weight differs from the baseline.  It maintains the
LCA closure of their endpoints and runs a link-cut tree on that compressed
forest.  This executable implements sums; the paper gives the abstract path
monoid version.

The index is mutable, not persistent.  Queries may rebalance internal trees
but do not change the represented forest.  AVL operations are worst-case
logarithmic; the link-cut backend is amortized logarithmic.  Python dictionaries
supply expected constant-time operations. Intrusive child lists avoid set
iteration after large-degree contractions; maps are periodically compacted.
Python integer arithmetic
is exact, with its usual bit cost, rather than unit cost for unbounded integers.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional


class CycleError(ValueError):
    """An insertion would create a cycle; the logical state is unchanged."""


@dataclass
class Counters:
    avl_steps: int = 0
    avl_rotations: int = 0
    lca_calls: int = 0
    lct_rotations: int = 0
    lct_access_steps: int = 0
    lct_pushes: int = 0
    lct_links: int = 0
    lct_cuts: int = 0
    virtual_insertions: int = 0
    virtual_deletions: int = 0
    edge_nodes_allocated: int = 0
    dictionary_compactions: int = 0

    def as_dict(self):
        return dict(vars(self))


@dataclass(slots=True)
class _AVLNode:
    key: int
    vertex: int
    left: Optional[_AVLNode] = None
    right: Optional[_AVLNode] = None
    height: int = 1


class _AVL:
    def __init__(self, stats: Counters):
        self.root = None
        self.stats = stats

    @staticmethod
    def _h(node):
        return node.height if node is not None else 0

    def _pull(self, node):
        node.height = 1 + max(self._h(node.left), self._h(node.right))

    def _left(self, node):
        self.stats.avl_rotations += 1
        out = node.right
        node.right = out.left
        out.left = node
        self._pull(node)
        self._pull(out)
        return out

    def _right(self, node):
        self.stats.avl_rotations += 1
        out = node.left
        node.left = out.right
        out.right = node
        self._pull(node)
        self._pull(out)
        return out

    def _balance(self, node):
        self._pull(node)
        if self._h(node.left) - self._h(node.right) > 1:
            if self._h(node.left.left) < self._h(node.left.right):
                node.left = self._left(node.left)
            return self._right(node)
        if self._h(node.right) - self._h(node.left) > 1:
            if self._h(node.right.right) < self._h(node.right.left):
                node.right = self._right(node.right)
            return self._left(node)
        return node

    def insert(self, key, vertex):
        def rec(node):
            self.stats.avl_steps += 1
            if node is None:
                return _AVLNode(key, vertex)
            if key < node.key:
                node.left = rec(node.left)
            elif key > node.key:
                node.right = rec(node.right)
            else:
                raise AssertionError("duplicate AVL key")
            return self._balance(node)
        self.root = rec(self.root)

    def delete(self, key):
        def rec(node, target):
            self.stats.avl_steps += 1
            if node is None:
                raise AssertionError("missing AVL key")
            if target < node.key:
                node.left = rec(node.left, target)
            elif target > node.key:
                node.right = rec(node.right, target)
            else:
                if node.left is None:
                    return node.right
                if node.right is None:
                    return node.left
                successor = node.right
                while successor.left is not None:
                    self.stats.avl_steps += 1
                    successor = successor.left
                node.key, node.vertex = successor.key, successor.vertex
                node.right = rec(node.right, successor.key)
            return self._balance(node)
        self.root = rec(self.root, key)

    def predecessor(self, key):
        node, result = self.root, None
        while node is not None:
            self.stats.avl_steps += 1
            if node.key < key:
                result, node = node.vertex, node.right
            else:
                node = node.left
        return result

    def lower_bound(self, key):
        node, result = self.root, None
        while node is not None:
            self.stats.avl_steps += 1
            if node.key >= key:
                result, node = node.vertex, node.left
            else:
                node = node.right
        return result

    def successor(self, key):
        return self.lower_bound(key + 1)


@dataclass(slots=True, eq=False)
class _LCTNode:
    value: int = 0
    total: int = 0
    left: Optional[_LCTNode] = None
    right: Optional[_LCTNode] = None
    parent: Optional[_LCTNode] = None
    reverse: bool = False

    def __post_init__(self):
        self.total = self.value


class _LinkCut:
    def __init__(self, stats):
        self.stats = stats

    @staticmethod
    def _aux_root(x):
        p = x.parent
        return p is None or (p.left is not x and p.right is not x)

    @staticmethod
    def _pull(x):
        x.total = x.value
        if x.left is not None:
            x.total += x.left.total
        if x.right is not None:
            x.total += x.right.total

    def _push(self, x):
        self.stats.lct_pushes += 1
        if x.reverse:
            x.left, x.right = x.right, x.left
            if x.left is not None:
                x.left.reverse = not x.left.reverse
            if x.right is not None:
                x.right.reverse = not x.right.reverse
            x.reverse = False

    def _rotate(self, x):
        self.stats.lct_rotations += 1
        p, g = x.parent, x.parent.parent
        if not self._aux_root(p):
            if g.left is p:
                g.left = x
            else:
                g.right = x
        x.parent = g
        if p.left is x:
            p.left = x.right
            if x.right is not None:
                x.right.parent = p
            x.right = p
        else:
            p.right = x.left
            if x.left is not None:
                x.left.parent = p
            x.left = p
        p.parent = x
        self._pull(p)
        self._pull(x)

    def _splay(self, x):
        stack, p = [x], x
        while not self._aux_root(p):
            p = p.parent
            stack.append(p)
        for p in reversed(stack):
            self._push(p)
        while not self._aux_root(x):
            p, g = x.parent, x.parent.parent
            if not self._aux_root(p):
                if (p.left is x) == (g.left is p):
                    self._rotate(p)
                else:
                    self._rotate(x)
            self._rotate(x)

    def access(self, x):
        last, y = None, x
        while y is not None:
            self.stats.lct_access_steps += 1
            self._splay(y)
            y.right = last
            if last is not None:
                last.parent = y
            self._pull(y)
            last, y = y, y.parent
        self._splay(x)

    def make_root(self, x):
        self.access(x)
        x.reverse = not x.reverse

    def find_root(self, x):
        self.access(x)
        self._push(x)
        while x.left is not None:
            x = x.left
            self._push(x)
        self._splay(x)
        return x

    def connected(self, x, y):
        return x is y or self.find_root(x) is self.find_root(y)

    def link_known_separate(self, x, y):
        self.stats.lct_links += 1
        self.make_root(x)
        x.parent = y

    def cut_adjacent(self, x, y):
        self.stats.lct_cuts += 1
        self.make_root(x)
        self.access(y)
        if y.left is not x or x.right is not None:
            raise AssertionError("LCT cut called on nonadjacent vertices")
        y.left = None
        x.parent = None
        self._pull(y)

    def set_value(self, x, value):
        self.access(x)
        x.value = value
        self._pull(x)

    def path_sum_known_connected(self, x, y):
        self.make_root(x)
        self.access(y)
        return y.total


@dataclass(slots=True)
class _VirtualVertex:
    parent: Optional[int]
    refs: int = 0
    node: _LCTNode = field(default_factory=_LCTNode)
    first_child: Optional[int] = None
    child_count: int = 0
    previous_sibling: Optional[int] = None
    next_sibling: Optional[int] = None


class StaticTree:
    """Immutable tree with O(n log n) Euler-RMQ preprocessing, O(1) LCA."""

    def __init__(self, n, edges, root=0):
        if n < 1 or not (0 <= root < n):
            raise ValueError("a nonempty tree and a valid root are required")
        self.n, self.root = n, root
        self.weights = {}
        adjacency = [[] for _ in range(n)]
        for u, v, w in edges:
            if not (0 <= u < n and 0 <= v < n) or u == v:
                raise ValueError("invalid tree edge")
            key = self.key(u, v)
            if key in self.weights:
                raise ValueError("duplicate tree edge")
            self.weights[key] = w
            adjacency[u].append((v, w))
            adjacency[v].append((u, w))
        if len(self.weights) != n - 1:
            raise ValueError("the baseline must have n-1 edges")
        self.parent = [-1] * n
        self.depth = [0] * n
        self.distance = [0] * n
        self.tin = [-1] * n
        self.tout = [-1] * n
        self.first = [-1] * n
        euler, timer = [], 0
        self.parent[root] = root
        stack = [(root, root, 0, False)]
        while stack:
            u, p, w, exiting = stack.pop()
            if exiting:
                self.tout[u] = timer
                if u != root:
                    euler.append(p)
                continue
            if self.tin[u] != -1:
                raise ValueError("the baseline contains a cycle")
            self.parent[u] = p
            self.tin[u] = timer
            timer += 1
            if u != root:
                self.depth[u] = self.depth[p] + 1
                self.distance[u] = self.distance[p] + w
            self.first[u] = len(euler)
            euler.append(u)
            stack.append((u, p, w, True))
            for v, edge_weight in reversed(adjacency[u]):
                if v != p:
                    stack.append((v, u, edge_weight, False))
        if timer != n:
            raise ValueError("the baseline is disconnected")
        self.rmq = [euler]
        span = 2
        while span <= len(euler):
            old, half = self.rmq[-1], span // 2
            row = []
            for i in range(len(euler) - span + 1):
                a, b = old[i], old[i + half]
                row.append(a if self.depth[a] <= self.depth[b] else b)
            self.rmq.append(row)
            span *= 2

    @staticmethod
    def key(u, v):
        return (u, v) if u < v else (v, u)

    def ancestor(self, u, v):
        return self.tin[u] <= self.tin[v] < self.tout[u]

    def lca(self, u, v):
        a, b = self.first[u], self.first[v]
        if a > b:
            a, b = b, a
        j = (b - a + 1).bit_length() - 1
        x, y = self.rmq[j][a], self.rmq[j][b - (1 << j) + 1]
        return x if self.depth[x] <= self.depth[y] else y

    def path_sum(self, u, v):
        w = self.lca(u, v)
        return self.distance[u] + self.distance[v] - 2 * self.distance[w]


class DeviationForest:
    """Forest differing in k edge records from a fixed weighted tree.

    Public operations:
        set_edge(u, v, weight_or_None): insert/delete/reweight; rejects cycles.
        cut(u, v), link(u, v, weight), reweight(u, v, weight), reset(u, v).
        connected(u, v), path_sum(u, v) (None if disconnected).

    k counts currently deleted baseline edges, changed baseline weights and
    inserted nonbaseline edges. Restoring a record decreases k immediately.
    An absent record is represented by None, so None is not a legal weight.
    """

    def __init__(self, base: StaticTree):
        self.base = base
        self.stats = Counters()
        self._ordered = _AVL(self.stats)
        self._lct = _LinkCut(self.stats)
        self._vertices = {base.root: _VirtualVertex(None)}
        self._ordered.insert(base.tin[base.root], base.root)
        self._base_edges = {}  # virtual child -> active LCT edge node or None
        self._extra_edges = {}  # nonbaseline key -> LCT edge node
        self.deviations = {}   # baseline deletion: None; present changed edge: weight
        self._map_peaks = {"_vertices": 1, "_base_edges": 0,
                           "_extra_edges": 0, "deviations": 0}

    @property
    def k(self):
        return len(self.deviations)

    def _validate_vertices(self, u, v):
        if not (isinstance(u, int) and isinstance(v, int)
                and 0 <= u < self.base.n and 0 <= v < self.base.n):
            raise ValueError("vertex outside the baseline tree")

    def _lca(self, u, v):
        self.stats.lca_calls += 1
        return self.base.lca(u, v)

    def _compact_maps(self):
        # Only four dictionaries are mutable. Rebuilding after a fourfold drop
        # charges O(1) amortized work to each removed live record. Retaining old
        # Python hash-table capacity would violate a current-size space bound.
        for name, peak in self._map_peaks.items():
            mapping = getattr(self, name)
            size = len(mapping)
            if size * 4 < peak:
                setattr(self, name, dict(mapping))
                self._map_peaks[name] = size
                self.stats.dictionary_compactions += 1
            elif size > peak:
                self._map_peaks[name] = size

    def _attach_child(self, parent, child):
        vp, vc = self._vertices[parent], self._vertices[child]
        first = vp.first_child
        vc.parent = parent
        vc.previous_sibling = None
        vc.next_sibling = first
        if first is not None:
            self._vertices[first].previous_sibling = child
        vp.first_child = child
        vp.child_count += 1

    def _detach_child(self, child):
        vc = self._vertices[child]
        vp = self._vertices[vc.parent]
        before, after = vc.previous_sibling, vc.next_sibling
        if before is None:
            vp.first_child = after
        else:
            self._vertices[before].next_sibling = after
        if after is not None:
            self._vertices[after].previous_sibling = before
        vp.child_count -= 1
        vc.previous_sibling = vc.next_sibling = None
        vc.parent = None

    def _children(self, x):
        child = self._vertices[x].first_child
        while child is not None:
            yield child
            child = self._vertices[child].next_sibling

    def _new_edge(self, u, v, weight):
        self.stats.edge_nodes_allocated += 1
        edge = _LCTNode(weight)
        self._lct.link_known_separate(self._vertices[u].node, edge)
        self._lct.link_known_separate(edge, self._vertices[v].node)
        return edge

    def _delete_edge(self, u, v, edge):
        self._lct.cut_adjacent(self._vertices[u].node, edge)
        self._lct.cut_adjacent(edge, self._vertices[v].node)

    def _create_base_edge(self, child):
        parent = self._vertices[child].parent
        key = self.base.key(parent, child)
        weight = self.base.distance[child] - self.base.distance[parent]
        if self.base.parent[child] == parent and key in self.deviations:
            weight = self.deviations[key]
        self._base_edges[child] = (None if weight is None else
                                  self._new_edge(parent, child, weight))

    def _remove_base_edge(self, child):
        edge = self._base_edges.pop(child)
        if edge is not None:
            self._delete_edge(self._vertices[child].parent, child, edge)

    def _insert_virtual(self, x, refs):
        self.stats.virtual_insertions += 1
        self._vertices[x] = _VirtualVertex(None, refs)
        self._ordered.insert(self.base.tin[x], x)

    def _erase_virtual(self, x):
        self.stats.virtual_deletions += 1
        self._ordered.delete(self.base.tin[x])
        del self._vertices[x]

    def _mark(self, x):
        if x in self._vertices:
            self._vertices[x].refs += 1
            return
        pred = self._ordered.predecessor(self.base.tin[x])
        succ = self._ordered.successor(self.base.tin[x])
        # The permanently retained root precedes every other vertex.
        assert pred is not None
        t = self._lca(x, pred)
        if succ is not None:
            candidate = self._lca(x, succ)
            if self.base.depth[candidate] > self.base.depth[t]:
                t = candidate
        if t not in self._vertices:
            c = self._ordered.lower_bound(self.base.tin[t])
            p = self._vertices[c].parent
            assert self.base.ancestor(p, t) and self.base.ancestor(t, c)
            assert p != t and c != t
            self._remove_base_edge(c)
            self._detach_child(c)
            self._insert_virtual(t, 0)
            self._attach_child(p, t)
            self._attach_child(t, c)
            self._create_base_edge(t)
            self._create_base_edge(c)
        if t == x:
            self._vertices[x].refs += 1
        else:
            self._insert_virtual(x, 1)
            self._attach_child(t, x)
            self._create_base_edge(x)

    def _suppress(self, x):
        vx = self._vertices[x]
        assert x != self.base.root and vx.refs == 0 and vx.child_count == 1
        c = vx.first_child
        p = vx.parent
        # A special edge cannot have an unmarked endpoint.
        assert self._base_edges[x] is not None and self._base_edges[c] is not None
        self._remove_base_edge(c)
        self._remove_base_edge(x)
        self._detach_child(c)
        self._detach_child(x)
        self._attach_child(p, c)
        self._erase_virtual(x)
        self._create_base_edge(c)

    def _unmark(self, x):
        vx = self._vertices[x]
        assert vx.refs > 0
        vx.refs -= 1
        if x == self.base.root or vx.refs > 0:
            return
        if vx.child_count == 1:
            self._suppress(x)
        elif vx.child_count == 0:
            p = vx.parent
            self._remove_base_edge(x)
            self._detach_child(x)
            self._erase_virtual(x)
            vp = self._vertices[p]
            if p != self.base.root and vp.refs == 0 and vp.child_count == 1:
                self._suppress(p)

    def edge_weight(self, u, v):
        self._validate_vertices(u, v)
        key = self.base.key(u, v)
        if key in self.deviations:
            return self.deviations[key]
        return self.base.weights.get(key)

    def set_edge(self, u, v, weight):
        """Assign a weight or delete (None); return whether the state changed.

        A rejected cycle leaves all edge records and terminal references intact.
        Internal splay shapes may change, just as on a successful read query.
        """
        self._validate_vertices(u, v)
        if u == v:
            raise ValueError("self-loops are not forest edges")
        key = self.base.key(u, v)
        old = self.edge_weight(u, v)
        if old == weight:
            return False
        is_base = key in self.base.weights
        old_deviation = key in self.deviations
        new_deviation = (weight != self.base.weights[key] if is_base
                         else weight is not None)
        self._mark(u)
        self._mark(v)
        try:
            if old is None and weight is not None:
                if self._lct.connected(self._vertices[u].node, self._vertices[v].node):
                    raise CycleError("the requested edge would create a cycle")
            if is_base:
                child = u if self.base.parent[u] == v else v
                parent = v if child == u else u
                assert self._vertices[child].parent == parent
                edge = self._base_edges[child]
            else:
                edge = self._extra_edges.get(key)
            if old is not None and weight is not None:
                self._lct.set_value(edge, weight)
            elif old is not None:
                self._delete_edge(u, v, edge)
                edge = None
            else:
                edge = self._new_edge(u, v, weight)
            if is_base:
                self._base_edges[child] = edge
            elif edge is None:
                self._extra_edges.pop(key, None)
            else:
                self._extra_edges[key] = edge
            if new_deviation:
                self.deviations[key] = weight
            else:
                self.deviations.pop(key, None)
            if not old_deviation and new_deviation:
                self._mark(u)
                self._mark(v)
            elif old_deviation and not new_deviation:
                self._unmark(v)
                self._unmark(u)
            return True
        finally:
            self._unmark(v)
            self._unmark(u)
            self._compact_maps()

    def cut(self, u, v):
        if self.edge_weight(u, v) is None:
            raise ValueError("cannot cut an absent edge")
        return self.set_edge(u, v, None)

    def link(self, u, v, weight):
        if weight is None:
            raise ValueError("None is reserved for absent edges")
        if self.edge_weight(u, v) is not None:
            raise ValueError("cannot link an already present edge")
        return self.set_edge(u, v, weight)

    def reweight(self, u, v, weight):
        if weight is None or self.edge_weight(u, v) is None:
            raise ValueError("reweight requires a present edge and a weight")
        return self.set_edge(u, v, weight)

    def reset(self, u, v):
        """Restore this one edge record to the immutable baseline."""
        self._validate_vertices(u, v)
        return self.set_edge(u, v, self.base.weights.get(self.base.key(u, v)))

    def path_sum(self, u, v):
        """Exact sum on the unique current path, or None if disconnected."""
        self._validate_vertices(u, v)
        self._mark(u)
        self._mark(v)
        try:
            x, y = self._vertices[u].node, self._vertices[v].node
            if not self._lct.connected(x, y):
                return None
            return self._lct.path_sum_known_connected(x, y)
        finally:
            self._unmark(v)
            self._unmark(u)
            self._compact_maps()

    def connected(self, u, v):
        """Connectivity query, with no logical mutation."""
        self._validate_vertices(u, v)
        self._mark(u)
        self._mark(v)
        try:
            return self._lct.connected(self._vertices[u].node, self._vertices[v].node)
        finally:
            self._unmark(v)
            self._unmark(u)
            self._compact_maps()

    def size_report(self):
        """Current retained overlay counts; excludes immutable base and counters."""
        vertices = len(self._vertices)
        base_active = sum(e is not None for e in self._base_edges.values())
        extra_active = len(self._extra_edges)
        return {"deviations": self.k, "virtual_vertices": vertices,
                "base_virtual_edges": len(self._base_edges),
                "active_base_edges": base_active, "extra_edges": extra_active,
                "active_lct_nodes": vertices + base_active + extra_active}

    def clone(self):
        """Copy the O(k+1)-size mutable overlay, sharing the immutable baseline.

        This creates an independent scenario, not a constant-time persistent
        version. Counters start at zero. Each scenario has its own amortized
        operation sequence; copying a splay state does not transfer credits.
        Iterative graph copying also avoids Python's recursive-copy depth limit.
        """
        out = object.__new__(DeviationForest)
        out.base = self.base
        out.stats = Counters()
        out._lct = _LinkCut(out.stats)
        out._ordered = _AVL(out.stats)
        old_nodes = [v.node for v in self._vertices.values()]
        old_nodes += [e for e in self._base_edges.values() if e is not None]
        old_nodes += list(self._extra_edges.values())
        copied = {id(node): _LCTNode(node.value) for node in old_nodes}
        for node in old_nodes:
            clone = copied[id(node)]
            clone.total, clone.reverse = node.total, node.reverse
            clone.left = copied[id(node.left)] if node.left is not None else None
            clone.right = copied[id(node.right)] if node.right is not None else None
            clone.parent = copied[id(node.parent)] if node.parent is not None else None
        out._vertices = {x: _VirtualVertex(v.parent, v.refs, copied[id(v.node)],
                                          v.first_child, v.child_count,
                                          v.previous_sibling, v.next_sibling)
                         for x, v in self._vertices.items()}
        out._base_edges = {x: copied[id(e)] if e is not None else None
                           for x, e in self._base_edges.items()}
        out._extra_edges = {key: copied[id(e)] for key, e in self._extra_edges.items()}
        out.deviations = dict(self.deviations)
        out._map_peaks = {name: len(getattr(out, name)) for name in self._map_peaks}
        root = self._ordered.root
        if root is not None:
            out._ordered.root = _AVLNode(root.key, root.vertex, height=root.height)
            stack = [(root, out._ordered.root)]
            while stack:
                old, new = stack.pop()
                for side in ["left", "right"]:
                    child = getattr(old, side)
                    if child is not None:
                        new_child = _AVLNode(child.key, child.vertex, height=child.height)
                        setattr(new, side, new_child)
                        stack.append((child, new_child))
        return out

    def check_invariants(self):
        """Expensive semantic representation checks, intended only for tests."""
        expected_refs = {}
        for u, v in self.deviations:
            expected_refs[u] = expected_refs.get(u, 0) + 1
            expected_refs[v] = expected_refs.get(v, 0) + 1
        root = self.base.root
        assert root in self._vertices and self._vertices[root].parent is None
        expected = set(expected_refs) | {root}
        ordered = sorted(expected, key=self.base.tin.__getitem__)
        expected.update(self.base.lca(a, b) for a, b in zip(ordered, ordered[1:]))
        assert set(self._vertices) == expected
        assert len(self._vertices) <= max(1, 2 * len(expected_refs) + 1)
        assert set(self._base_edges) == set(self._vertices) - {root}
        for x, vx in self._vertices.items():
            assert vx.refs == expected_refs.get(x, 0)
            if x != root:
                p = vx.parent
                assert x in self._children(p)
                assert self.base.ancestor(p, x)
                assert not any(z not in (p, x) and self.base.ancestor(p, z)
                               and self.base.ancestor(z, x) for z in self._vertices)
            if x != root and vx.refs == 0:
                assert vx.child_count >= 2
            children = list(self._children(x))
            assert len(children) == vx.child_count
            previous = None
            for c in children:
                assert self._vertices[c].parent == x
                assert self._vertices[c].previous_sibling == previous
                previous = c
        # Verify the AVL shape, balance and complete key inventory.
        def avl(node, low=-1, high=self.base.n):
            if node is None:
                return 0, []
            assert low < node.key < high
            hl, left = avl(node.left, low, node.key)
            hr, right = avl(node.right, node.key, high)
            assert abs(hl - hr) <= 1 and node.height == 1 + max(hl, hr)
            assert self.base.tin[node.vertex] == node.key
            return node.height, left + [node.vertex] + right
        _, order = avl(self._ordered.root)
        assert set(order) == set(self._vertices)
        return True


if __name__ == "__main__":
    baseline = StaticTree(6, [(0, 1, 2), (1, 2, 3), (1, 3, 5),
                              (3, 4, 7), (3, 5, 11)])
    forest = DeviationForest(baseline)
    assert forest.path_sum(2, 5) == 19
    forest.cut(1, 3)
    assert forest.path_sum(2, 5) is None
    forest.link(2, 4, 13)
    assert forest.path_sum(0, 5) == 36
    forest.cut(2, 4)
    forest.reset(1, 3)
    assert forest.k == 0 and forest.path_sum(2, 5) == 19
    print("DeviationForest demonstration passed", forest.size_report())
