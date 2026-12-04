"""AnchorForest: persistent sparse edits to one fixed weighted tree.

This is an exact, dependency-free reference implementation.  The LCA-closed
virtual tree is maintained incrementally: activating or deactivating one
terminal changes at most two virtual vertices.  All dictionaries are immutable
AVL trees.  A version never mutates any state reachable from an old version.

The graph backend deliberately scans the O(k) compressed graph and uses DFS.
Consequently this executable has O(k + log(k+2)) path-query and cycle-check
work under ordinary Python dictionary accounting, NOT the logarithmic
dynamic-tree latency in the accompanying theorem.  No worst-case hashing
guarantee is asserted for its temporary dictionaries.
The theorem replaces this transparent backend by a worst-case dynamic tree.

Weights are arbitrary Python integers.  Complexity counts arithmetic and
comparison operations; Python big-integer bit costs are additional.

Public API:
    base = BaseTree(n, [(u, v, weight), ...], root=0)
    v0 = base.initial()
    v1 = v0.set_edge(u, v, None)       # delete
    v2 = v1.set_edge(a, b, weight)     # insert or replace; reject a cycle
    v2.path_sum(x, y)                 # int, or None if disconnected
    v2.path_edges(x, y)               # oriented EdgeStep tuple, or None
    v2.query(x, y)                    # PathResult with operation counters
    v2.k                             # current edge deviations from the base
    v2.fork()                        # the same immutable handle

The baseline is a connected tree; live versions may be disconnected forests.
"""

from __future__ import annotations

from dataclasses import dataclass, fields
from typing import Any, Iterable, Iterator, Optional


class CycleError(ValueError):
    """An insertion would make the represented undirected graph cyclic."""


@dataclass(frozen=True, slots=True)
class OperationStats:
    avl_nodes: int = 0
    rotations: int = 0
    terminal_activations: int = 0
    terminal_deactivations: int = 0
    virtual_vertices_added: int = 0
    virtual_vertices_removed: int = 0
    virtual_edges_added: int = 0
    virtual_edges_removed: int = 0
    skeleton_vertices: int = 0
    backend_vertices_scanned: int = 0
    backend_overrides_scanned: int = 0
    search_vertices: int = 0
    expanded_edges: int = 0


class _Counter:
    def __init__(self) -> None:
        for f in fields(OperationStats):
            setattr(self, f.name, 0)

    def freeze(self) -> OperationStats:
        return OperationStats(**{f.name: getattr(self, f.name)
                                 for f in fields(OperationStats)})


@dataclass(frozen=True, slots=True)
class _Node:
    key: Any
    value: Any
    left: Optional[_Node]
    right: Optional[_Node]
    height: int
    size: int


_MISSING = object()


def _height(t: Optional[_Node]) -> int:
    return 0 if t is None else t.height


def _size(t: Optional[_Node]) -> int:
    return 0 if t is None else t.size


def _node(key: Any, value: Any, left: Optional[_Node],
          right: Optional[_Node], c: _Counter) -> _Node:
    c.avl_nodes += 1
    return _Node(key, value, left, right,
                 1 + max(_height(left), _height(right)),
                 1 + _size(left) + _size(right))


def _rotate_left(t: _Node, c: _Counter) -> _Node:
    r = t.right
    assert r is not None
    c.rotations += 1
    return _node(r.key, r.value,
                 _node(t.key, t.value, t.left, r.left, c), r.right, c)


def _rotate_right(t: _Node, c: _Counter) -> _Node:
    l = t.left
    assert l is not None
    c.rotations += 1
    return _node(l.key, l.value, l.left,
                 _node(t.key, t.value, l.right, t.right, c), c)


def _balance(t: _Node, c: _Counter) -> _Node:
    b = _height(t.left) - _height(t.right)
    if b > 1:
        assert t.left is not None
        if _height(t.left.left) < _height(t.left.right):
            t = _node(t.key, t.value, _rotate_left(t.left, c), t.right, c)
        return _rotate_right(t, c)
    if b < -1:
        assert t.right is not None
        if _height(t.right.right) < _height(t.right.left):
            t = _node(t.key, t.value, t.left, _rotate_right(t.right, c), c)
        return _rotate_left(t, c)
    return t


def _get(t: Optional[_Node], key: Any, default: Any = _MISSING) -> Any:
    while t is not None:
        if key < t.key:
            t = t.left
        elif t.key < key:
            t = t.right
        else:
            return t.value
    return default


def _set(t: Optional[_Node], key: Any, value: Any, c: _Counter) -> _Node:
    if t is None:
        return _node(key, value, None, None, c)
    if key < t.key:
        return _balance(_node(t.key, t.value, _set(t.left, key, value, c),
                              t.right, c), c)
    if t.key < key:
        return _balance(_node(t.key, t.value, t.left,
                              _set(t.right, key, value, c), c), c)
    return _node(key, value, t.left, t.right, c)


def _minimum(t: _Node) -> _Node:
    while t.left is not None:
        t = t.left
    return t


def _maximum(t: _Node) -> _Node:
    while t.right is not None:
        t = t.right
    return t


def _delete(t: Optional[_Node], key: Any, c: _Counter) -> Optional[_Node]:
    if t is None:
        return None
    if key < t.key:
        new = _delete(t.left, key, c)
        if new is t.left:
            return t
        return _balance(_node(t.key, t.value, new, t.right, c), c)
    if t.key < key:
        new = _delete(t.right, key, c)
        if new is t.right:
            return t
        return _balance(_node(t.key, t.value, t.left, new, c), c)
    if t.left is None:
        return t.right
    if t.right is None:
        return t.left
    s = _minimum(t.right)
    return _balance(_node(s.key, s.value, t.left,
                          _delete(t.right, s.key, c), c), c)


def _predecessor(t: Optional[_Node], key: Any) -> Optional[_Node]:
    found = None
    while t is not None:
        if t.key < key:
            found, t = t, t.right
        else:
            t = t.left
    return found


def _successor(t: Optional[_Node], key: Any,
               inclusive: bool = False) -> Optional[_Node]:
    found = None
    while t is not None:
        if key < t.key or (inclusive and key == t.key):
            found, t = t, t.left
        else:
            t = t.right
    return found


def _items(t: Optional[_Node]) -> Iterator[tuple[Any, Any]]:
    stack = []
    while stack or t is not None:
        while t is not None:
            stack.append(t)
            t = t.left
        t = stack.pop()
        yield t.key, t.value
        t = t.right


def _check_avl(t: Optional[_Node]) -> tuple[int, int]:
    if t is None:
        return 0, 0
    lh, ls = _check_avl(t.left)
    rh, rs = _check_avl(t.right)
    assert abs(lh-rh) <= 1
    assert t.height == 1+max(lh, rh)
    assert t.size == 1+ls+rs
    if t.left is not None:
        assert _maximum(t.left).key < t.key
    if t.right is not None:
        assert t.key < _minimum(t.right).key
    return t.height, t.size


@dataclass(frozen=True, slots=True, init=False)
class BaseTree:
    """One immutable connected base tree and a shared O(1)-query LCA index.

    Construction uses O(n log(n+1)) time and words.  Euler preorder, depths,
    and additive root distances support constant-time compressed edge sums.
    The implementation uses no recursion proportional to the base-tree depth.
    """

    n: int
    root: int
    parent: tuple[int, ...]
    parent_weight: tuple[int, ...]
    depth: tuple[int, ...]
    prefix: tuple[int, ...]
    tin: tuple[int, ...]
    tout: tuple[int, ...]
    preorder: tuple[int, ...]
    first: tuple[int, ...]
    euler: tuple[int, ...]
    rmq: tuple[tuple[int, ...], ...]
    total_weight: int

    def __init__(self, n: int, edges: Iterable[tuple[int, int, int]],
                 root: int = 0) -> None:
        if not isinstance(n, int) or n < 1:
            raise ValueError("n must be a positive integer")
        if not isinstance(root, int) or not 0 <= root < n:
            raise ValueError("root is outside the vertex range")
        es = list(edges)
        if len(es) != n-1:
            raise ValueError("the baseline must contain exactly n-1 edges")
        adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
        seen_edges = set()
        for u, v, w in es:
            if not isinstance(u, int) or not isinstance(v, int) or not (0 <= u < n and 0 <= v < n):
                raise ValueError("edge endpoint is outside the vertex range")
            if u == v:
                raise ValueError("the baseline has a self-loop")
            if not isinstance(w, int):
                raise TypeError("weights must be Python integers")
            key = (min(u, v), max(u, v))
            if key in seen_edges:
                raise ValueError("the baseline has a duplicate edge")
            seen_edges.add(key)
            adj[u].append((v, w)); adj[v].append((u, w))
        for ns in adj:
            ns.sort()
        par = [-1]*n; pw = [0]*n; dep = [0]*n; pref = [0]*n
        tin = [-1]*n; tout = [-1]*n; first = [-1]*n
        preorder: list[int] = []; euler: list[int] = []
        stack = [(0, root, -1, 0)]
        while stack:
            action, v, p, w = stack.pop()
            if action == 1:
                tout[v] = len(preorder)
            elif action == 2:
                euler.append(v)
            else:
                if tin[v] != -1:
                    raise ValueError("the baseline has a cycle")
                par[v] = p; pw[v] = w
                dep[v] = 0 if p < 0 else dep[p]+1
                pref[v] = 0 if p < 0 else pref[p]+w
                tin[v] = len(preorder); preorder.append(v)
                first[v] = len(euler); euler.append(v)
                stack.append((1, v, p, w))
                for z, wz in reversed(adj[v]):
                    if z != p:
                        stack.append((2, v, p, w))
                        stack.append((0, z, v, wz))
        if len(preorder) != n:
            raise ValueError("the baseline is disconnected")
        rmq = [tuple(euler)]
        length = 2
        while length <= len(euler):
            previous = rmq[-1]
            half = length//2
            row = []
            for i in range(len(euler)-length+1):
                a, b = previous[i], previous[i+half]
                row.append(a if dep[a] <= dep[b] else b)
            rmq.append(tuple(row))
            length *= 2
        for key, val in dict(n=n, root=root, parent=tuple(par),
                             parent_weight=tuple(pw), depth=tuple(dep),
                             prefix=tuple(pref), tin=tuple(tin), tout=tuple(tout),
                             preorder=tuple(preorder), first=tuple(first),
                             euler=tuple(euler), rmq=tuple(rmq),
                             total_weight=sum(pw)).items():
            object.__setattr__(self, key, val)

    def check_vertex(self, v: int) -> None:
        if not isinstance(v, int) or not 0 <= v < self.n:
            raise ValueError("vertex is outside the baseline range")

    def lca(self, u: int, v: int) -> int:
        self.check_vertex(u); self.check_vertex(v)
        lo, hi = sorted((self.first[u], self.first[v]))
        power = (hi-lo+1).bit_length()-1
        a, b = self.rmq[power][lo], self.rmq[power][hi-(1 << power)+1]
        return a if self.depth[a] <= self.depth[b] else b

    def is_ancestor(self, a: int, b: int) -> bool:
        return self.tin[a] <= self.tin[b] < self.tout[a]

    def base_child(self, u: int, v: int) -> Optional[int]:
        if self.parent[u] == v:
            return u
        if self.parent[v] == u:
            return v
        return None

    def initial(self) -> Version:
        c = _Counter()
        virtual = _set(None, self.tin[self.root],
                       _Vertex(self.root, None, None), c)
        marks = _set(None, self.tin[self.root], 1, c)
        return Version(self, None, None, virtual, marks, 0, self.total_weight,
                       OperationStats())


@dataclass(frozen=True, slots=True)
class _Vertex:
    vertex: int
    parent: Optional[int]
    children: Optional[_Node]


@dataclass(frozen=True, slots=True)
class EdgeStep:
    """One oriented logical edge of a reported original-vertex path."""
    u: int
    v: int
    weight: int
    is_base: bool


@dataclass(frozen=True, slots=True)
class PathResult:
    total: Optional[int]
    edges: Optional[tuple[EdgeStep, ...]]
    stats: OperationStats


@dataclass(frozen=True, slots=True)
class _Segment:
    u: int
    v: int
    weight: int
    is_base: bool


class _Working:
    """A private operation builder; only its root variables are mutable."""

    def __init__(self, version: Version, counter: _Counter) -> None:
        self.base = version.base
        self.overrides = version._overrides
        self.added = version._added
        self.virtual = version._virtual
        self.marks = version._marks
        self.c = counter

    def vertex(self, x: int) -> _Vertex:
        val = _get(self.virtual, self.base.tin[x])
        assert val is not _MISSING
        return val

    def put(self, rec: _Vertex) -> None:
        self.virtual = _set(self.virtual, self.base.tin[rec.vertex], rec, self.c)

    def mark_count(self, x: int) -> int:
        return _get(self.marks, self.base.tin[x], 0)

    def _attach_leaf(self, x: int, p: int) -> None:
        pr = self.vertex(p)
        self.put(_Vertex(p, pr.parent,
                         _set(pr.children, self.base.tin[x], x, self.c)))
        self.put(_Vertex(x, p, None))
        self.c.virtual_vertices_added += 1
        self.c.virtual_edges_added += 1

    def _split_edge(self, x: int, child: int) -> None:
        cr = self.vertex(child)
        p = cr.parent
        assert p is not None
        assert self.base.is_ancestor(p, x) and self.base.is_ancestor(x, child)
        pr = self.vertex(p)
        kids = _delete(pr.children, self.base.tin[child], self.c)
        kids = _set(kids, self.base.tin[x], x, self.c)
        self.put(_Vertex(p, pr.parent, kids))
        self.put(_Vertex(child, x, cr.children))
        self.put(_Vertex(x, p, _set(None, self.base.tin[child], child, self.c)))
        self.c.virtual_vertices_added += 1
        self.c.virtual_edges_removed += 1
        self.c.virtual_edges_added += 2

    def activate(self, x: int) -> None:
        """Add one reason for retaining x; at most two new virtual vertices."""
        tx = self.base.tin[x]
        count = self.mark_count(x)
        if count == 0:
            self.c.terminal_activations += 1
            if _get(self.virtual, tx) is _MISSING:
                assert self.marks is not None
                p = _predecessor(self.marks, tx) or _maximum(self.marks)
                s = _successor(self.marks, tx) or _minimum(self.marks)
                pv, sv = self.base.preorder[p.key], self.base.preorder[s.key]
                a1, a2 = self.base.lca(x, pv), self.base.lca(x, sv)
                a = a1 if self.base.depth[a1] >= self.base.depth[a2] else a2
                if _get(self.virtual, self.base.tin[a]) is _MISSING:
                    child = _successor(self.virtual, self.base.tin[a], inclusive=True)
                    assert child is not None
                    assert self.base.is_ancestor(a, child.value.vertex)
                    self._split_edge(a, child.value.vertex)
                if x != a:
                    self._attach_leaf(x, a)
        self.marks = _set(self.marks, tx, count+1, self.c)

    def _remove_leaf(self, x: int) -> int:
        rec = self.vertex(x)
        p = rec.parent
        assert p is not None and rec.children is None
        pr = self.vertex(p)
        self.put(_Vertex(p, pr.parent,
                         _delete(pr.children, self.base.tin[x], self.c)))
        self.virtual = _delete(self.virtual, self.base.tin[x], self.c)
        self.c.virtual_vertices_removed += 1
        self.c.virtual_edges_removed += 1
        return p

    def _suppress_unary(self, x: int) -> None:
        rec = self.vertex(x)
        p = rec.parent
        assert p is not None and _size(rec.children) == 1
        child = _minimum(rec.children).value
        cr, pr = self.vertex(child), self.vertex(p)
        kids = _delete(pr.children, self.base.tin[x], self.c)
        kids = _set(kids, self.base.tin[child], child, self.c)
        self.put(_Vertex(p, pr.parent, kids))
        self.put(_Vertex(child, p, cr.children))
        self.virtual = _delete(self.virtual, self.base.tin[x], self.c)
        self.c.virtual_vertices_removed += 1
        self.c.virtual_edges_removed += 2
        self.c.virtual_edges_added += 1

    def deactivate(self, x: int) -> None:
        """Remove one reason for retaining x; suppress at most two vertices."""
        count = self.mark_count(x)
        assert count > 0
        if count > 1:
            self.marks = _set(self.marks, self.base.tin[x], count-1, self.c)
            return
        assert x != self.base.root
        self.marks = _delete(self.marks, self.base.tin[x], self.c)
        self.c.terminal_deactivations += 1
        rec = self.vertex(x)
        degree = _size(rec.children)
        if degree == 1:
            self._suppress_unary(x)
        elif degree == 0:
            p = self._remove_leaf(x)
            pr = self.vertex(p)
            if self.mark_count(p) == 0 and _size(pr.children) == 1:
                self._suppress_unary(p)

    def adjacency(self) -> dict[int, list[tuple[int, _Segment]]]:
        """Materialize only the O(k) skeleton, never the n-vertex graph."""
        out: dict[int, list[tuple[int, _Segment]]] = {}
        overrides = dict(_items(self.overrides))
        self.c.backend_overrides_scanned += len(overrides)
        self.c.skeleton_vertices = max(self.c.skeleton_vertices, _size(self.virtual))
        for _, rec in _items(self.virtual):
            self.c.backend_vertices_scanned += 1
            out.setdefault(rec.vertex, [])
            p, v = rec.parent, rec.vertex
            if p is None:
                continue
            changed = (overrides.get(v, _MISSING)
                       if self.base.parent[v] == p else _MISSING)
            if changed is None:
                continue
            weight = (self.base.prefix[v]-self.base.prefix[p]
                      if changed is _MISSING else changed)
            seg = _Segment(p, v, weight, True)
            out.setdefault(p, []).append((v, seg))
            out[v].append((p, seg))
        for (u, v), weight in _items(self.added):
            seg = _Segment(u, v, weight, False)
            out[u].append((v, seg)); out[v].append((u, seg))
        return out

    def path(self, u: int, v: int, expand: bool) -> tuple[Optional[int], Optional[tuple[EdgeStep, ...]]]:
        if u == v:
            return 0, () if expand else None
        self.activate(u); self.activate(v)
        adj = self.adjacency()
        previous: dict[int, tuple[int, _Segment]] = {}
        seen = {u}
        stack = [(u, 0)]
        total = None
        while stack:
            x, value = stack.pop()
            self.c.search_vertices += 1
            if x == v:
                total = value
                break
            for y, seg in adj[x]:
                if y not in seen:
                    seen.add(y)
                    previous[y] = (x, seg)
                    stack.append((y, value+seg.weight))
        if total is None or not expand:
            return total, None
        segments = []
        x = v
        while x != u:
            p, seg = previous[x]
            segments.append((p, x, seg)); x = p
        answer: list[EdgeStep] = []
        for x, y, seg in reversed(segments):
            if not seg.is_base:
                answer.append(EdgeStep(x, y, seg.weight, False))
                self.c.expanded_edges += 1
                continue
            down: list[EdgeStep] = []
            z = seg.v
            while z != seg.u:
                p = self.base.parent[z]
                # A nontrivial corridor is certified free of modified edges:
                # both endpoints of every modified base edge are retained.
                w = seg.weight if self.base.parent[seg.v] == seg.u else self.base.parent_weight[z]
                down.append(EdgeStep(p, z, w, True))
                z = p
            self.c.expanded_edges += len(down)
            if x == seg.u:
                answer.extend(reversed(down))
            else:
                answer.extend(EdgeStep(e.v, e.u, e.weight, True) for e in down)
        return total, tuple(answer)


@dataclass(frozen=True, slots=True)
class Version:
    """An immutable forest version, sharing all unchanged AVL nodes."""

    base: BaseTree
    _overrides: Optional[_Node]
    _added: Optional[_Node]
    _virtual: Optional[_Node]
    _marks: Optional[_Node]
    deleted_base_edges: int
    total_weight: int
    last_update: OperationStats

    @property
    def k(self) -> int:
        return _size(self._overrides)+_size(self._added)

    @property
    def virtual_size(self) -> int:
        return _size(self._virtual)

    @property
    def terminal_size(self) -> int:
        return _size(self._marks)

    @property
    def component_count(self) -> int:
        """Number of full-graph components, including unmarked isolated sites."""
        return 1+self.deleted_base_edges-_size(self._added)

    def fork(self) -> Version:
        return self

    def edge_weight(self, u: int, v: int) -> Optional[int]:
        self.base.check_vertex(u); self.base.check_vertex(v)
        if u == v:
            return None
        child = self.base.base_child(u, v)
        if child is not None:
            return _get(self._overrides, child, self.base.parent_weight[child])
        return _get(self._added, (min(u, v), max(u, v)), None)

    def set_edge(self, u: int, v: int, weight: Optional[int]) -> Version:
        """Assign/delete one unordered edge; exact base assignments cancel.

        Insertion into a connected component raises CycleError and leaves all
        versions unchanged.  Deleting an absent edge is a semantic no-op.
        """
        self.base.check_vertex(u); self.base.check_vertex(v)
        if weight is not None and not isinstance(weight, int):
            raise TypeError("weights must be Python integers or None")
        if u == v:
            if weight is not None:
                raise CycleError("a self-loop is not a forest edge")
            return self
        old = self.edge_weight(u, v)
        c = _Counter()
        if old is None and weight is not None:
            connected, _ = _Working(self, c).path(u, v, False)
            if connected is not None:
                raise CycleError("the edge endpoints are already connected")
        w = _Working(self, c)
        child = self.base.base_child(u, v)
        if child is not None:
            before = _get(w.overrides, child) is not _MISSING
            after = weight != self.base.parent_weight[child]
            if after:
                w.overrides = _set(w.overrides, child, weight, c)
            else:
                w.overrides = _delete(w.overrides, child, c)
        else:
            key = (min(u, v), max(u, v))
            before = _get(w.added, key) is not _MISSING
            after = weight is not None
            if after:
                w.added = _set(w.added, key, weight, c)
            else:
                w.added = _delete(w.added, key, c)
        # Mutation of the logical edge precedes removal of terminal reasons.
        # Thus a suppressed zero-reference node is incident only to base paths.
        if after and not before:
            w.activate(u); w.activate(v)
        elif before and not after:
            w.deactivate(u); w.deactivate(v)
        c.skeleton_vertices = max(c.skeleton_vertices, _size(w.virtual))
        deleted = self.deleted_base_edges
        if child is not None:
            deleted += int(weight is None)-int(old is None)
        total_weight = self.total_weight-(0 if old is None else old)+(0 if weight is None else weight)
        return Version(self.base, w.overrides, w.added, w.virtual, w.marks,
                       deleted, total_weight, c.freeze())

    def query(self, u: int, v: int, *, expand: bool = False) -> PathResult:
        self.base.check_vertex(u); self.base.check_vertex(v)
        c = _Counter()
        total, edges = _Working(self, c).path(u, v, expand)
        return PathResult(total, edges, c.freeze())

    def path_sum(self, u: int, v: int) -> Optional[int]:
        return self.query(u, v).total

    def path_edges(self, u: int, v: int) -> Optional[tuple[EdgeStep, ...]]:
        result = self.query(u, v, expand=True)
        return result.edges

    def logical_edges(self) -> tuple[tuple[int, int, int], ...]:
        """Explicit full-graph export for debugging, outside fast-query claims."""
        result = []
        for v in range(self.base.n):
            p = self.base.parent[v]
            if p >= 0:
                weight = _get(self._overrides, v, self.base.parent_weight[v])
                if weight is not None:
                    result.append((min(p, v), max(p, v), weight))
        result.extend((u, v, weight) for (u, v), weight in _items(self._added))
        return tuple(sorted(result))

    def assert_invariants(self) -> None:
        """Expensive debug audit, independent of the operation-time claims."""
        for t in (self._overrides, self._added, self._virtual, self._marks):
            _check_avl(t)
        counts = {self.base.root: 1}
        for child, value in _items(self._overrides):
            assert value != self.base.parent_weight[child]
            for x in (child, self.base.parent[child]):
                counts[x] = counts.get(x, 0)+1
        assert self.deleted_base_edges == sum(value is None for _, value in _items(self._overrides))
        for (u, v), value in _items(self._added):
            assert self.base.base_child(u, v) is None
            assert value is not None
            for x in (u, v):
                counts[x] = counts.get(x, 0)+1
        actual_counts = {self.base.preorder[t]: count for t, count in _items(self._marks)}
        assert counts == actual_counts
        terminals = sorted(counts, key=lambda x: self.base.tin[x])
        expected = set(terminals)
        expected.update(self.base.lca(a, b) for a, b in zip(terminals, terminals[1:]))
        records = {rec.vertex: rec for _, rec in _items(self._virtual)}
        assert set(records) == expected
        assert len(records) <= 2*len(terminals)-1
        assert len(records) <= 4*self.k+1
        for x, rec in records.items():
            _check_avl(rec.children)
            if x == self.base.root:
                assert rec.parent is None
            else:
                ancestors = [a for a in records if a != x and self.base.is_ancestor(a, x)]
                parent = max(ancestors, key=lambda a: self.base.depth[a])
                assert rec.parent == parent
                assert _get(records[parent].children, self.base.tin[x]) == x
            assert {y for _, y in _items(rec.children)} == {y for y, yr in records.items() if yr.parent == x}
            if x not in counts:
                assert _size(rec.children) >= 2
        # Every modified base edge is one direct virtual edge.
        for child, _ in _items(self._overrides):
            assert records[child].parent == self.base.parent[child]
        # Check the O(k) active skeleton really is a forest.
        adj = _Working(self, _Counter()).adjacency()
        active_edges = sum(len(v) for v in adj.values())//2
        assert active_edges == len(adj)-1-self.deleted_base_edges+_size(self._added)
        assert len(adj)-active_edges == self.component_count
        seen = set()
        for root in adj:
            if root in seen:
                continue
            stack = [(root, None)]
            while stack:
                x, p = stack.pop()
                assert x not in seen
                seen.add(x)
                for y, _ in adj[x]:
                    if y != p:
                        stack.append((y, x))


__all__ = ["BaseTree", "Version", "CycleError", "EdgeStep", "PathResult", "OperationStats"]
