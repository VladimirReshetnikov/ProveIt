"""Static weighted-tree transshipment index with a signed shortcut query."""

from bisect import bisect_left, bisect_right


class TreeOracle:
    """Vertices are 0,...,n-1. Positive vertex demands denote net supply."""

    def __init__(self, demands, edges, root=0):
        self.n = n = len(demands)
        if not 0 <= root < n or sum(demands) != 0:
            raise ValueError("expected a nonempty tree and balanced demands")
        self.root = root
        self.total_supply = sum(max(b, 0) for b in demands)
        edges = list(edges)
        if len(edges) != n - 1:
            raise ValueError("expected n-1 edges")
        adj = [[] for _ in demands]
        for u, v, length in edges:
            if not (0 <= u < n and 0 <= v < n) or length < 0:
                raise ValueError("bad endpoint or negative length")
            adj[u].append((v, length))
            adj[v].append((u, length))

        parent = [-1] * n
        parent[root] = root
        self._depth = [0] * n
        weight = [0] * n
        order = []
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            for u, length in adj[v]:
                if parent[u] != -1:
                    continue
                parent[u] = v
                self._depth[u] = self._depth[v] + 1
                weight[u] = length
                stack.append(u)
        if len(order) != n:
            raise ValueError("tree must be connected")

        self.subtree = list(demands)
        size = [1] * n
        for v in reversed(order[1:]):
            self.subtree[parent[v]] += self.subtree[v]
            size[parent[v]] += size[v]
        self.tin = [0] * n
        self._end = [0] * n
        for i, v in enumerate(order):
            self.tin[v] = i
            self._end[v] = i + size[v]
        self._build_lca(adj, parent)

        self.base_cost = sum(w * abs(f) for w, f in zip(weight, self.subtree))
        self._signed_weight = [0] * n
        self._zero_weight = [0] * n
        keys = sorted([0, *self.subtree, *(-f for f in self.subtree)])
        self._keys = [x for i, x in enumerate(keys) if i == 0 or keys[i - 1] != x]
        self._zero_rank = bisect_left(self._keys, 0)
        # The zero node is a shared, indefinitely expandable empty subtree.
        # Node fields are left id, right id, total weight, and first moment.
        self._nodes = [(0, 0, 0, 0)]
        self._witness = [None]
        self._counts = [0]
        self._plus = [0] * n
        self._minus = [0] * n
        for v in order[1:]:
            p, f, w = parent[v], self.subtree[v], weight[v]
            self._signed_weight[v] = self._signed_weight[p] + w * ((f > 0) - (f < 0))
            self._zero_weight[v] = self._zero_weight[p] + (w if f == 0 else 0)
            for version, key in ((self._plus, f), (self._minus, -f)):
                version[v] = self._insert(version[p], 0, len(self._keys),
                                          bisect_left(self._keys, key), w, w * key, v)

    def _build_lca(self, adj, parent):
        # RMQ on the Euler walk: first visits are indexed at append time.
        self._first = [0] * self.n
        walk = []
        stack = [(self.root, True)]
        while stack:
            v, enter = stack.pop()
            if enter:
                self._first[v] = len(walk)
                for u, _ in reversed(adj[v]):
                    if parent[u] == v:
                        stack.append((v, False))
                        stack.append((u, True))
            walk.append(v)
        self._rmq = [walk]
        half = 1
        while 2 * half <= len(walk):
            previous = self._rmq[-1]
            row = []
            for i in range(len(walk) + 1 - 2 * half):
                a, b = previous[i], previous[i + half]
                row.append(a if self._depth[a] <= self._depth[b] else b)
            self._rmq.append(row)
            half *= 2

    def _insert(self, node, lo, hi, i, w, moment, vertex):
        left, right, weight, first = self._nodes[node]
        if hi - lo > 1:
            mid = (lo + hi) // 2
            if i < mid:
                left = self._insert(left, lo, mid, i, w, moment, vertex)
            else:
                right = self._insert(right, mid, hi, i, w, moment, vertex)
        self._witness.append(vertex if hi - lo == 1 else None)
        self._counts.append(self._counts[node] + 1)
        self._nodes.append((left, right, weight + w, first + moment))
        return len(self._nodes) - 1

    def ancestor(self, a, b):
        """Return whether a is an ancestor of b, including equality."""
        return self.tin[a] <= self.tin[b] < self._end[a]

    def lca(self, a, b):
        lo, hi = sorted((self._first[a], self._first[b]))
        power = (hi - lo + 1).bit_length() - 1
        row = self._rmq[power]
        left, right = row[lo], row[hi + 1 - (1 << power)]
        return left if self._depth[left] <= self._depth[right] else right

    def path_slope(self, ancestor, descendant):
        """Return (signed nonzero weight, zero-flow weight) on the segment."""
        if not self.ancestor(ancestor, descendant):
            raise ValueError("expected an ancestor and its descendant")
        return (self._signed_weight[descendant] - self._signed_weight[ancestor],
                self._zero_weight[descendant] - self._zero_weight[ancestor])

    def break_even_price(self, u, v):
        """Strict savings iff positive capacity and symmetric price < threshold."""
        a = self.lca(u, v)
        zero = self._zero_weight[u] + self._zero_weight[v] - 2 * self._zero_weight[a]
        return max(0, abs(self._signed_weight[u] - self._signed_weight[v]) - zero)

    def _absolute(self, root, x):
        """Return the weight integral of |f-x| for one root histogram."""
        nodes = self._nodes
        stop = bisect_right(self._keys, x)
        lo, hi, node = 0, len(self._keys), root
        below_w = below_m = 0
        while node and lo < stop:
            left, right, w, m = nodes[node]
            if hi <= stop:
                below_w += w
                below_m += m
                break
            mid = (lo + hi) // 2
            if stop <= mid:
                node, hi = left, mid
            else:
                below_w += nodes[left][2]
                below_m += nodes[left][3]
                node, lo = right, mid
        _, _, total_w, total_m = nodes[root]
        return x * (2 * below_w - total_w) + total_m - 2 * below_m

    def path_cost(self, ancestor, descendant, z):
        """Cost on (ancestor,descendant] when every upward flow changes by z."""
        if not self.ancestor(ancestor, descendant):
            raise ValueError("expected an ancestor and its descendant")
        return (self._absolute(self._plus[descendant], -z)
                - self._absolute(self._plus[ancestor], -z))

    def _shortcut_minimizer(self, a, u, v, positive, negative):
        # Histogram H = H+(u)-H+(a)+H-(v)-H-(a). A tariff adds a slope
        # jump of positive+negative at zero. The initial slope is -W-negative.
        nodes = self._nodes
        p, q, r, s = self._plus[u], self._plus[a], self._minus[v], self._minus[a]
        goal = nodes[p][2] - nodes[q][2] + nodes[r][2] - nodes[s][2] + negative
        if goal == 0:
            return 0
        lo, hi = 0, len(self._keys)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            pl, ql, rl, sl = (nodes[i][0] for i in (p, q, r, s))
            jump = 2 * (nodes[pl][2] - nodes[ql][2] + nodes[rl][2] - nodes[sl][2])
            if lo <= self._zero_rank < mid:
                jump += positive + negative
            if goal <= jump:
                p, q, r, s = pl, ql, rl, sl
                hi = mid
            else:
                goal -= jump
                p, q, r, s = (nodes[i][1] for i in (p, q, r, s))
                lo = mid
        return self._keys[lo]

    def shortcut(self, u, v, price, capacity=None, reverse_price=None):
        """Return (minimum cost, signed u-to-v flow) with one hypothetical edge.

        Tree costs and prices are nonnegative. Reverse price defaults to the
        forward price. Capacity, when present, bounds the absolute edge flow.
        The special case capacity=0 disables the shortcut.
        """
        if not (0 <= u < self.n and 0 <= v < self.n):
            raise ValueError("bad shortcut endpoint")
        reverse = price if reverse_price is None else reverse_price
        if price < 0 or reverse < 0 or (capacity is not None and capacity < 0):
            raise ValueError("negative price or capacity")
        a = self.lca(u, v)
        x = self._shortcut_minimizer(a, u, v, price, reverse)
        if capacity is not None:
            x = min(capacity, max(-capacity, x))
        previous = self.path_cost(a, u, 0) + self.path_cost(a, v, 0)
        updated = self.path_cost(a, u, -x) + self.path_cost(a, v, x)
        tariff = price * x if x >= 0 else reverse * -x
        return self.base_cost + updated - previous + tariff, x

    def _nearest_zero(self, roots, below):
        """Nearest supported signed tree flow <=0 (or >=0), including weightless edges."""
        def search(roots, lo, hi):
            if (below and lo > self._zero_rank) or (not below and hi <= self._zero_rank):
                return None
            p, q, r, s = roots
            counts = self._counts
            if counts[p] - counts[q] + counts[r] - counts[s] == 0:
                return None
            if hi - lo == 1:
                return self._keys[lo]
            mid = (lo + hi) // 2
            for side in ((1, 0) if below else (0, 1)):
                child = tuple(self._nodes[i][side] for i in roots)
                result = search(child, mid, hi) if side else search(child, lo, mid)
                if result is not None:
                    return result
            return None

        return search(roots, 0, len(self._keys))

    def best_exchange(self, u, v, price, force=False):
        """Add u--v and optionally delete a cycle edge, minimizing tree cost.

        Return (cost, signed shortcut flow, child of deleted tree edge).
        By default a tie retains the original tree, represented by
        (base_cost, 0, None). Set force=True to require a tree-edge deletion.
        """
        best, x = self.shortcut(u, v, price)
        a = self.lca(u, v)
        if best == self.base_cost:
            if not force:
                return best, 0, None
            if u == v:
                raise ValueError("a self-loop cannot replace a tree edge")
            roots = self._plus[u], self._plus[a], self._minus[v], self._minus[a]
            candidates = [self._nearest_zero(roots, side) for side in (True, False)]
            constant = self.base_cost - self.path_cost(a, u, 0) - self.path_cost(a, v, 0)
            best, x = min(
                (constant + self.path_cost(a, u, -z) + self.path_cost(a, v, z)
                 + price * abs(z), z) for z in candidates if z is not None
            )
        # The most recent occurrence of this flow on its root path is a witness.
        i = bisect_right(self._keys, x) - 1
        for node in (self._plus[u], self._minus[v]):
            lo, hi = 0, len(self._keys)
            while node and hi - lo > 1:
                mid = (lo + hi) // 2
                if i < mid:
                    node, hi = self._nodes[node][0], mid
                else:
                    node, lo = self._nodes[node][1], mid
            found = self._witness[node]
            if found is not None and found != a and self.ancestor(a, found):
                return best, x, found
        raise AssertionError("selected shortcut flow without a cycle-edge witness")
