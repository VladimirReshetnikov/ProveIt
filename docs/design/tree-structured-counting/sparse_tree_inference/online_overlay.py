"""Online inference over prime fields. The contraction backend uses splay link-cut trees.

TreeBase is immutable after construction. An OnlineOverlay owns its own mutable
sparse tree. Edge edits are indexed by the child of the edited original edge.
Matrices are ordered from parent state (row) to child state (column).
"""
from inference import SparseOverlay, _multiply


class _EventNode:
    __slots__ = "key", "left", "right", "height"

    def __init__(self, key):
        self.key, self.height = key, 1
        self.left = self.right = None


def _height(node):
    return node.height if node else 0


def _resize(node):
    node.height = 1 + max(_height(node.left), _height(node.right))


def _rotate_avl(node, left):
    if left:
        top = node.right
        node.right, top.left = top.left, node
    else:
        top = node.left
        node.left, top.right = top.right, node
    _resize(node)
    _resize(top)
    return top


def _event_edit(node, key, insert):
    if node is None:
        if not insert:
            raise KeyError(key)
        return _EventNode(key)
    if key < node.key:
        node.left = _event_edit(node.left, key, insert)
    elif key > node.key:
        node.right = _event_edit(node.right, key, insert)
    elif insert:
        raise ValueError("duplicate event")
    else:
        if not node.left or not node.right:
            return node.left or node.right
        successor = node.right
        while successor.left:
            successor = successor.left
        node.key = successor.key
        node.right = _event_edit(node.right, successor.key, False)
    _resize(node)
    diff = _height(node.left) - _height(node.right)
    if diff > 1:
        if _height(node.left.right) > _height(node.left.left):
            node.left = _rotate_avl(node.left, True)
        return _rotate_avl(node, False)
    if diff < -1:
        if _height(node.right.left) > _height(node.right.right):
            node.right = _rotate_avl(node.right, False)
        return _rotate_avl(node, True)
    return node


class _PathNode:
    """A preferred-path vertex. Off-path child messages are keyed by child ID."""
    __slots__ = ("site", "p", "pnt", "left", "right", "first", "offs",
                 "incoming", "unary", "local", "product")

    def __init__(self, site, p, identity, unary):
        self.site, self.p = site, p
        self.pnt = self.left = self.right = None
        self.offs = {}
        self.incoming, self.unary = identity, unary
        self.refresh()

    def refresh(self):
        weight = self.unary[:]
        for message in self.offs.values():
            weight = [a*b % self.p for a, b in zip(weight, message)]
        self.local = [[a*b % self.p for a, b in zip(row, weight)]
                      for row in self.incoming]
        self.pull()

    def pull(self):
        self.first = self.left.first if self.left else self.site
        product = self.local
        if self.left:
            product = _multiply(self.left.product, product, self.p)
        if self.right:
            product = _multiply(product, self.right.product, self.p)
        self.product = product

    def message(self):
        return [sum(row) % self.p for row in self.product]


def _aux_root(x):
    return x.pnt is None or (x is not x.pnt.left and x is not x.pnt.right)


def _rotate(x):
    p = x.pnt
    g = p.pnt
    if not _aux_root(p):
        if p is g.left:
            g.left = x
        else:
            g.right = x
    x.pnt = g
    if x is p.left:
        p.left, x.right = x.right, p
        moved = p.left
    else:
        p.right, x.left = x.left, p
        moved = p.right
    if moved:
        moved.pnt = p
    p.pnt = x
    p.pull()
    x.pull()


def _splay(x):
    while not _aux_root(x):
        p = x.pnt
        if not _aux_root(p):
            if (x is p.left) == (p is p.pnt.left):
                _rotate(p)
            else:
                _rotate(x)
        _rotate(x)


def _access(x):
    """Expose root..x, transferring child messages as preferred edges change."""
    last = None
    v = x
    while v:
        _splay(v)
        parent_path = v.pnt
        if v.right:
            v.offs[v.right.first] = v.right.message()
        if last:
            del v.offs[last.first]
            last.pnt = v
        v.right = last
        v.refresh()
        last, v = v, parent_path
    _splay(x)


def _cut(child):
    _access(child)
    previous = child.left
    assert previous is not None
    child.left = None
    previous.pnt = None
    child.pull()


def _link(parent, child, kernel):
    _access(child)
    assert child.left is None
    child.incoming = kernel
    child.refresh()
    _access(parent)
    child.pnt = parent
    parent.offs[child.site] = child.message()
    parent.refresh()


class OnlineOverlay(SparseOverlay):
    """Replace/reset unary or pair factors; read a partition or singleton marginal.

    set_edge(child, matrix) edits the edge from parents[child] to child.
    reset_edge(child) restores it. set_unary and reset do the same for a vertex.
    marginal and joint return unnormalized values, including when the total is 0.
    """

    def __init__(self, base):
        super().__init__(base)
        self.events = None
        for t in (base.open[0], base.close[0]):
            self._insert_event(t)
        self.edge_edits = {}
        self.identity = [[int(i == j) for j in range(base.d)] for i in range(base.d)]
        self.nodes = {0: _PathNode(0, base.p, self.identity, base.local_unary(0, []))}
        self._cache_total()

    def _before(self, t):
        node, answer = self.events, None
        while node:
            if node.key < t:
                answer, node = node.key, node.right
            else:
                node = node.left
        assert answer is not None
        return answer

    def _insert_event(self, t):
        self.events = _event_edit(self.events, t, True)

    def _remove_event(self, t):
        self.events = _event_edit(self.events, t, False)

    def _needed(self, v):
        return (v in self.overrides or v in self.edge_edits or
                any(w in self.edge_edits for w in self.base.children[v]))

    def _discard(self, v):
        super()._discard(v)
        del self.nodes[v]

    def _add(self, v):
        super()._add(v)
        unary = self.base.local_unary(v, [], self.overrides.get(v))
        self.nodes[v] = _PathNode(v, self.base.p, self.identity, unary)

    def _refresh_unary(self, v):
        node = self.nodes[v]
        _access(node)
        node.unary = self.base.local_unary(v, self.children[v], self.overrides.get(v))
        node.refresh()

    def _attach(self, v, w):
        self.children[v].append(w)
        self.parent[w] = v
        matrix = self.edge_edits[w] if w in self.edge_edits and self.base.parents[w] == v else self.base.leg(v, w)
        self.kernels[w] = matrix
        self._refresh_unary(v)
        _link(self.nodes[v], self.nodes[w], matrix)

    def _detach(self, v, w):
        _cut(self.nodes[w])
        super()._detach(v, w)
        self._refresh_unary(v)

    def _cache_total(self):
        root = self.nodes[0]
        _access(root)
        self.total = sum(root.message()) % self.base.p

    def partition(self):
        return self.total

    def set_unary(self, v, weights):
        self._validate_site(v)
        if len(weights) != self.base.d:
            raise ValueError("incorrect state count")
        weights = [x % self.base.p for x in weights]
        if weights == self.base.unary[v]:
            self.reset(v)
            return
        self._ensure(v)
        self.overrides[v] = weights
        self._refresh_unary(v)
        self._cache_total()

    def reset(self, v):
        self._validate_site(v)
        if v in self.overrides:
            del self.overrides[v]
            self._refresh_unary(v)
            self._prune(v)
            self._cache_total()

    def _validate_edge(self, w):
        if not 0 < w < self.base.n:
            raise ValueError("expected a nonroot child")

    def _refresh_edge(self, w, matrix):
        node = self.nodes[w]
        _access(node)
        node.incoming = self.kernels[w] = matrix
        node.refresh()

    def set_edge(self, w, matrix):
        self._validate_edge(w)
        d = self.base.d
        if len(matrix) != d or any(len(row) != d for row in matrix):
            raise ValueError("incorrect matrix dimension")
        matrix = [[x % self.base.p for x in row] for row in matrix]
        if matrix == self.base.kernel[w]:
            self.reset_edge(w)
            return
        self._ensure(self.base.parents[w])
        self._ensure(w)
        self.edge_edits[w] = matrix
        self._refresh_edge(w, matrix)
        self._cache_total()

    def reset_edge(self, w):
        self._validate_edge(w)
        if w in self.edge_edits:
            del self.edge_edits[w]
            self._refresh_edge(w, self.base.kernel[w])
            parent = self.base.parents[w]
            self._prune(w)
            if parent in self.nodes:
                self._prune(parent)
            self._cache_total()

    def marginal(self, v):
        self._validate_site(v)
        temporary = v not in self.nodes
        self._ensure(v)
        try:
            node = self.nodes[v]
            _access(node)
            return [sum(col) % self.base.p for col in zip(*node.product)]
        finally:
            if temporary:
                self._prune(v)

    def joint(self, v, w):
        """Ordinary implementation using d clamped singleton queries."""
        self._validate_site(v)
        self._validate_site(w)
        old = self.overrides.get(v, self.base.unary[v])[:]
        result = []
        try:
            for state, weight in enumerate(old):
                mask = [0] * self.base.d
                mask[state] = weight
                self.set_unary(v, mask)
                result.append(self.marginal(w))
        finally:
            self.set_unary(v, old)
        return result
