"""Exact sparse unary overlays on binary pairwise trees over a prime field.

This reference maintains the virtual tree by local edits and calls the rank
index for each compressed edge. For clarity it uses a sorted list for event
predecessors and evaluates the virtual tree by ordinary
message passing. It does not implement the paper's dynamic top-tree layer.
"""
from bisect import bisect_left, insort

from rank_paths import RankPaths


def _multiply(a, b, p):
    return [[sum(x * y for x, y in zip(row, col)) % p for col in zip(*b)]
            for row in a]


def _apply(matrix, vector, p):
    return [sum(x * y for x, y in zip(row, vector)) % p for row in matrix]


def _pointwise(a, b, p):
    return [x * y % p for x, y in zip(a, b)]


class _EulerMin:
    """Plus/minus-one Euler depth RMQ with microblock tables and block sparse table."""

    def __init__(self, depths):
        self.depths = depths
        self.size = b = max(1, (len(depths).bit_length() - 1) // 2)
        self.blocks = []
        minima = []
        cache = {}
        for start in range(0, len(depths), b):
            end = min(start + b, len(depths))
            signature = 0
            for i in range(start + 1, end):
                signature = 2 * signature + (depths[i] > depths[i - 1])
            key = (end - start, signature)
            if key not in cache:
                table = []
                for i in range(start, end):
                    current = i
                    row = []
                    for j in range(i, end):
                        if depths[j] < depths[current]:
                            current = j
                        row.append(current - start)
                    table.append(row)
                cache[key] = table
            self.blocks.append(cache[key])
            minima.append(start + cache[key][0][-1])
        self.levels = [minima]
        span = 1
        while 2 * span <= len(minima):
            prev = self.levels[-1]
            self.levels.append([self._lower(prev[i], prev[i + span])
                                for i in range(len(prev) - span)])
            span *= 2

    def _lower(self, i, j):
        return i if self.depths[i] <= self.depths[j] else j

    def _within(self, left, right):
        block, i = divmod(left, self.size)
        return block * self.size + self.blocks[block][i][right - left]

    def query(self, left, right):
        a, b = left // self.size, right // self.size
        if a == b:
            return self._within(left, right)
        res = self._lower(self._within(left, (a + 1) * self.size - 1),
                          self._within(b * self.size, right))
        length = b - a - 1
        if length:
            h = length.bit_length() - 1
            row = self.levels[h]
            res = self._lower(res, self._lower(row[a + 1], row[b - (1 << h)]))
        return res


class TreeBase:
    """Shared model. Vertex 0 is root and parent indices precede child indices.

    unary[v][s] is a base unary weight. kernel[v][s][t] is the weight
    of (parents[v],v); kernel[0] is ignored. p must be prime.
    """

    def __init__(self, parents, unary, kernel, p):
        self.root = 0
        self.parents = list(parents)
        self.n = len(parents)
        if not self.n or parents[0] != -1 or len(unary) != self.n or len(kernel) != self.n:
            raise ValueError("expected a nonempty topologically numbered tree")
        self.d = len(unary[0])
        self.p = p
        self.children = [[] for _ in parents]
        self.unary = [[a % p for a in row] for row in unary]
        if not self.d or any(len(row) != self.d for row in unary):
            raise ValueError("inconsistent unary dimensions")
        self.kernel = [None]
        for v in range(1, self.n):
            par = parents[v]
            if not 0 <= par < v or len(self.children[par]) == 2:
                raise ValueError("tree must be binary with parent indices first")
            self.children[par].append(v)
            if len(kernel[v]) != self.d or any(len(row) != self.d for row in kernel[v]):
                raise ValueError("inconsistent edge dimensions")
            self.kernel.append([[a % p for a in row] for row in kernel[v]])

        self.open = [0] * self.n
        self.close = [0] * self.n
        self.events = []
        stack = [(0, True)]
        while stack:
            v, entering = stack.pop()
            (self.open if entering else self.close)[v] = len(self.events)
            self.events.append((v, entering))
            if entering:
                stack.append((v, False))
                stack.extend((w, True) for w in reversed(self.children[v]))

        self._first = [None] * self.n
        self._tour = []
        depth = [0] * self.n
        for v in range(1, self.n):
            depth[v] = depth[parents[v]] + 1
        for v, entering in self.events:
            if entering:
                self._first[v] = len(self._tour)
                self._tour.append(v)
            elif v != 0:
                self._tour.append(parents[v])
        self._rmq = _EulerMin([depth[v] for v in self._tour])

        # messages[v] is the unmodified contribution of v's subtree at its parent.
        self.messages = [None] * self.n
        identity = [[int(i == j) for j in range(self.d)] for i in range(self.d)]
        labels = [identity] + [None] * (self.n - 1)
        for v in reversed(range(self.n)):
            full = self.unary[v][:]
            for w in self.children[v]:
                full = _pointwise(full, self.messages[w], p)
                side = self.unary[v][:]
                for sibling in self.children[v]:
                    if sibling != w:
                        side = _pointwise(side, self.messages[sibling], p)
                labels[w] = [[a * side[i] % p for a in row]
                             for i, row in enumerate(self.kernel[w])]
            if v:
                self.messages[v] = _apply(self.kernel[v], full, p)
        self.paths = RankPaths(parents, labels, p)

    def ancestor(self, x, y):
        return self.open[x] <= self.open[y] <= self.close[x]

    def lca(self, x, y):
        a, b = sorted((self._first[x], self._first[y]))
        return self._tour[self._rmq.query(a, b)]

    def direction(self, v, w):
        return next(c for c in self.children[v] if self.ancestor(c, w))

    def leg(self, v, w):
        c = self.direction(v, w)
        if c == w:
            return self.kernel[c]
        return _multiply(self.kernel[c], self.paths.query(c, w), self.p)

    edge = leg

    def local_unary(self, v, active_children, override=None):
        active = {self.direction(v, w) for w in active_children}
        h = (self.unary[v] if override is None else override)[:]
        for c in self.children[v]:
            if c not in active:
                h = _pointwise(h, self.messages[c], self.p)
        return h

    def overlay(self):
        return SparseOverlay(self)


class SparseOverlay:
    """An independent mutable override dictionary and contracted decorated tree."""

    def __init__(self, base):
        self.base = base
        self.overrides = {}
        self.parent = {0: None}
        self.children = {0: []}
        self.kernels = {}
        self.events = [base.open[0], base.close[0]]

    def _add(self, v):
        self.parent[v] = None
        self.children[v] = []
        self._insert_event(self.base.open[v])
        self._insert_event(self.base.close[v])

    def _before(self, t):
        return self.events[bisect_left(self.events, t) - 1]

    def _insert_event(self, t):
        insort(self.events, t)

    def _remove_event(self, t):
        self.events.pop(bisect_left(self.events, t))

    def _needed(self, v):
        return v in self.overrides

    def _discard(self, v):
        del self.parent[v], self.children[v]
        self._remove_event(self.base.open[v])
        self._remove_event(self.base.close[v])

    def _attach(self, v, w):
        self.children[v].append(w)
        self.parent[w] = v
        self.kernels[w] = self.base.leg(v, w)

    def _detach(self, v, w):
        self.children[v].remove(w)
        self.parent[w] = None
        del self.kernels[w]

    def _ensure(self, x):
        if x in self.parent:
            return
        base = self.base
        event = self._before(base.open[x])
        v, entering = base.events[event]
        z = v if entering else self.parent[v]
        c = base.direction(z, x)
        w = next((w for w in self.children[z] if base.ancestor(c, w)), None)
        self._add(x)
        if w is None:
            self._attach(z, x)
            return
        self._detach(z, w)
        if base.ancestor(x, w):
            self._attach(z, x)
            self._attach(x, w)
            return
        split = base.lca(x, w)
        self._add(split)
        self._attach(z, split)
        self._attach(split, w)
        self._attach(split, x)

    def _prune(self, v):
        while v != 0 and not self._needed(v) and len(self.children[v]) < 2:
            parent = self.parent[v]
            self._detach(parent, v)
            if self.children[v]:
                w = self.children[v][0]
                self._detach(v, w)
                self._attach(parent, w)
            self._discard(v)
            v = parent

    def _validate_site(self, v):
        if not 0 <= v < self.base.n:
            raise ValueError("vertex outside model")

    def set_unary(self, v, weights):
        self._validate_site(v)
        if len(weights) != self.base.d:
            raise ValueError("incorrect state count")
        weights = [a % self.base.p for a in weights]
        if weights == self.base.unary[v]:
            self.reset(v)
        else:
            self._ensure(v)
            self.overrides[v] = weights

    def reset(self, v):
        self._validate_site(v)
        if v in self.overrides:
            del self.overrides[v]
            self._prune(v)

    def _local(self, v):
        return self.base.local_unary(v, self.children[v], self.overrides.get(v))

    def _messages(self):
        order = [self.base.events[t][0] for t in self.events if self.base.events[t][1]]
        down, incoming = {}, {}
        for v in reversed(order):
            h = self._local(v)
            for w in self.children[v]:
                h = _pointwise(h, incoming[w], self.base.p)
            down[v] = h
            if v:
                incoming[v] = _apply(self.kernels[v], h, self.base.p)
        return down, incoming

    def partition(self):
        down, _ = self._messages()
        return sum(down[0]) % self.base.p

    def marginal(self, v):
        """Unnormalized conditional partition for each state of v, including Z=0."""
        self._validate_site(v)
        temporary = v not in self.parent
        self._ensure(v)
        try:
            down, incoming = self._messages()
            path = []
            x = v
            while x != 0:
                path.append(x)
                x = self.parent[x]
            outside = [1] * self.base.d
            for w in reversed(path):
                x = self.parent[w]
                h = _pointwise(outside, self._local(x), self.base.p)
                for sibling in self.children[x]:
                    if sibling != w:
                        h = _pointwise(h, incoming[sibling], self.base.p)
                outside = _apply(zip(*self.kernels[w]), h, self.base.p)
            return _pointwise(outside, down[v], self.base.p)
        finally:
            if temporary:
                self._prune(v)
