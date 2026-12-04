"""Exact transport cost after a sparse balance change on a weighted cactus."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from heapq import merge
from itertools import accumulate

if __package__:
    from .cycle import Cycle
else:
    from cycle import Cycle


class _Profile:
    """A sum of convex profiles, normalized to zero at the origin."""

    def __init__(self, slope=0, jumps=()):
        self.slope = slope
        points, weights = [], []
        for point, weight in jumps:
            if points and point == points[-1]:
                weights[-1] += weight
            else:
                points.append(point)
                weights.append(weight)
        self.points = points
        self.weights = weights
        self.prefix_weight = list(accumulate(weights, initial=0))
        self.prefix_moment = list(accumulate(
            (p * w for p, w in zip(points, weights)), initial=0))
        self.origin_moment = self.prefix_moment[bisect_left(points, 0)]

    def change(self, amount):
        j = bisect_right(self.points, amount)
        return ((self.slope + self.prefix_weight[j]) * amount
                - self.prefix_moment[j] + self.origin_moment)

    @staticmethod
    def add(left, right):
        if left is None or right is None:
            return right if left is None else left
        jumps = merge(zip(left.points, left.weights),
                      zip(right.points, right.weights))
        return _Profile(left.slope + right.slope, jumps)


class _RangeProfiles:
    """Segment tree for evaluating a sum of normalized profiles on [i,j)."""

    def __init__(self, leaves):
        self.capacity = 1 << (len(leaves) - 1).bit_length()
        self.tree = [None] * (2 * self.capacity)
        self.tree[self.capacity:self.capacity + len(leaves)] = leaves
        for i in range(self.capacity - 1, 0, -1):
            self.tree[i] = _Profile.add(self.tree[2*i], self.tree[2*i + 1])

    def change(self, begin, end, amount):
        i, j = begin + self.capacity, end + self.capacity
        total = 0
        while i < j:
            if i % 2:
                if self.tree[i] is not None:
                    total += self.tree[i].change(amount)
                i += 1
            if j % 2:
                j -= 1
                if self.tree[j] is not None:
                    total += self.tree[j].change(amount)
            i //= 2
            j //= 2
        return total


def _blocks(n, edges):
    """Recover the edge-disjoint fundamental cycles and remaining bridges."""
    graph = [[] for _ in range(n)]
    seen = set()
    for i, (u, v, weight) in enumerate(edges):
        if not (isinstance(u, int) and isinstance(v, int)
                and 0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("invalid edge endpoints")
        if not isinstance(weight, int) or weight <= 0:
            raise ValueError("edge lengths must be positive integers")
        pair = (min(u, v), max(u, v))
        if pair in seen:
            raise ValueError("parallel edges are unsupported")
        seen.add(pair)
        graph[u].append((v, i))
        graph[v].append((u, i))

    depth, parent, parent_edge = [-1] * n, [-1] * n, [-1] * n
    depth[0] = 0
    next_neighbor = [0] * n
    stack = [0]
    chords = []
    while stack:
        u = stack[-1]
        j = next_neighbor[u]
        if j == len(graph[u]):
            stack.pop()
            continue
        next_neighbor[u] += 1
        v, edge = graph[u][j]
        if edge == parent_edge[u]:
            continue
        if depth[v] == -1:
            parent[v], parent_edge[v], depth[v] = u, edge, depth[u] + 1
            stack.append(v)
        elif depth[v] < depth[u]:
            chords.append((u, v, edge))
    if any(d < 0 for d in depth):
        raise ValueError("the graph must be connected")

    used = set()
    blocks = []
    for descendant, ancestor, chord in chords:
        vertices = [descendant]
        edge_ids = []
        v = descendant
        while v != ancestor:
            edge = parent_edge[v]
            if edge in used:
                raise ValueError("the graph is not a cactus")
            used.add(edge)
            edge_ids.append(edge)
            v = parent[v]
            vertices.append(v)
        used.add(chord)
        blocks.append((vertices[::-1], list(reversed(edge_ids)) + [chord]))
    for v in range(1, n):
        edge = parent_edge[v]
        if edge not in used:
            blocks.append(([parent[v], v], [edge]))
    return blocks


class CactusTransport:
    """A fixed baseline with independent online sparse sensitivity queries.

    Vertices are numbered 0,...,n-1. Edges are (u,v,positive_length)
    triples. The integer baseline and every signed change must sum to zero.
    query accepts a dictionary or an iterable of (vertex, signed_amount).
    """

    def __init__(self, n, edges, baseline):
        if not isinstance(n, int) or n < 1:
            raise ValueError("n must be a positive integer")
        baseline = list(baseline)
        if (len(baseline) != n or any(not isinstance(b, int) for b in baseline)
                or sum(baseline) != 0):
            raise ValueError("baseline must contain n balanced integer supplies")
        self.n = n
        edges = tuple(edges)
        blocks = _blocks(n, edges)
        count = n + len(blocks)
        tree = [[] for _ in range(count)]
        for b, (vertices, _) in enumerate(blocks, n):
            for v in vertices:
                tree[b].append(v)
                tree[v].append(b)

        self.parent = [-1] * count
        order, stack = [], [0]
        while stack:
            u = stack.pop()
            order.append(u)
            for v in tree[u]:
                if v != self.parent[u]:
                    self.parent[v] = u
                    stack.append(v)

        self.size = [1] * count
        self.heavy = [-1] * count
        mass = baseline + [0] * len(blocks)
        for u in reversed(order[1:]):
            p = self.parent[u]
            self.size[p] += self.size[u]
            mass[p] += mass[u]
            if self.heavy[p] < 0 or self.size[u] > self.size[self.heavy[p]]:
                self.heavy[p] = u

        # Heavy-first preorder gives contiguous chains and contiguous subtrees.
        self.head, self.pos = [-1] * count, [-1] * count
        timer = 0
        pending = [(0, 0)]
        while pending:
            u, h = pending.pop()
            self.head[u], self.pos[u] = h, timer
            timer += 1
            for v in tree[u]:
                if self.parent[v] == u and v != self.heavy[u]:
                    pending.append((v, v))
            if self.heavy[u] >= 0:
                pending.append((self.heavy[u], h))

        leaves = [None] * count
        self.cycles = {}
        self.baseline_cost = 0
        self._edge_info = [None] * len(edges)
        self._baseline_mass = mass
        for b, (vertices, edge_ids) in enumerate(blocks, n):
            pivot = self.parent[b]
            child = self.heavy[b]
            if len(vertices) == 2:
                edge = edge_ids[0]
                tail, _, w = edges[edge]
                self._edge_info[edge] = (b, 0, 1 if tail == child else -1)
                self.baseline_cost += w * abs(mass[child])
                profile = _Profile(-w, [(-mass[child], 2*w)])
            else:
                pivot_index = vertices.index(pivot)
                vertices = vertices[pivot_index:] + vertices[:pivot_index]
                edge_ids = edge_ids[pivot_index:] + edge_ids[:pivot_index]
                weights = [edges[e][2] for e in edge_ids]
                for j, e in enumerate(edge_ids):
                    sign = 1 if edges[e][0] == vertices[j] else -1
                    self._edge_info[e] = (b, j, sign)
                levels = list(accumulate((mass[v] for v in vertices[1:]),
                                         initial=0))
                cycle = Cycle(weights, levels)
                indices = {v: i for i, v in enumerate(vertices)}
                value, slope, jumps = cycle.profile(0, indices[child])
                self.baseline_cost += value
                profile = _Profile(slope, jumps)
                self.cycles[b] = (cycle, indices, value, profile)
            leaves[self.pos[child]] = profile
        self.profiles = _RangeProfiles(leaves)

    def query(self, changes):
        """Return the new optimal cost for this query, preserving the baseline."""
        return self._evaluate(changes, witness=False)

    def solve(self, changes):
        """Return the exact cost and an on-demand optimal flow for every input edge."""
        return self._evaluate(changes, witness=True)

    def _evaluate(self, changes, witness):
        items = changes.items() if hasattr(changes, "items") else changes
        marks = defaultdict(int)
        for v, delta in items:
            if not isinstance(v, int) or v < 0 or v >= self.n:
                raise ValueError("invalid changed vertex")
            if not isinstance(delta, int):
                raise ValueError("changes must be integer amounts")
            marks[v] += delta
        if sum(marks.values()) != 0:
            raise ValueError("changes must sum to zero")
        active = sorted((self.pos[v], v, d) for v, d in marks.items() if d)
        if not active:
            if witness:
                return TransportScenario(self, self.baseline_cost, [], [0], {})
            return self.baseline_cost

        events = defaultdict(int)
        exceptions = defaultdict(lambda: defaultdict(int))
        for _, v, delta in active:
            while v >= 0:
                h = self.head[v]
                events[self.pos[h]] += delta
                events[self.pos[v] + 1] -= delta
                p = self.parent[h]
                if p in self.cycles:
                    exceptions[p][h] += delta
                v = p

        total = self.baseline_cost
        running, prev = 0, 0
        for pos, change in sorted(events.items()):
            if running and prev < pos:
                total += self.profiles.change(prev, pos, running)
            running += change
            prev = pos

        marked_pos = [pos for pos, _, _ in active]
        marked_sum = list(accumulate((delta for _, _, delta in active), initial=0))
        optimal_cycles = {}
        for block, pulses in exceptions.items():
            light = {v: d for v, d in pulses.items() if d}
            if not light:
                continue
            h = self.heavy[block]
            lo = bisect_left(marked_pos, self.pos[h])
            hi = bisect_left(marked_pos, self.pos[h] + self.size[h])
            heavy_flow = marked_sum[hi] - marked_sum[lo]
            cycle, indices, baseline_value, profile = self.cycles[block]
            local = {indices[v]: d for v, d in light.items()}
            local[indices[h]] = heavy_flow
            local[0] = -sum(local.values())
            cost, median = cycle.minimizer(local)
            total += cost - baseline_value - profile.change(heavy_flow)
            if witness:
                ports = sorted(i for i, delta in local.items() if delta)
                offsets = list(accumulate((local[i] for i in ports), initial=0))
                optimal_cycles[block] = (median, ports, offsets)
        if witness:
            return TransportScenario(self, total, marked_pos, marked_sum, optimal_cycles)
        return total


class TransportScenario:
    """An optimal flow on the original oriented input edges of a sparse scenario."""

    def __init__(self, index, cost, marked_positions, marked_sums, optimal_cycles):
        self.cost = cost
        self._index = index
        self._positions = marked_positions
        self._sums = marked_sums
        self._cycles = optimal_cycles

    def _subtree_change(self, v):
        start = self._index.pos[v]
        stop = start + self._index.size[v]
        left = bisect_left(self._positions, start)
        right = bisect_left(self._positions, stop)
        return self._sums[right] - self._sums[left]

    def edge_flow(self, edge_index):
        """Return signed flow on this zero-based edge, from its input tail to head."""
        idx = self._index
        if not isinstance(edge_index, int) or not 0 <= edge_index < len(idx._edge_info):
            raise IndexError("edge index outside the original graph")
        block, edge_on_cycle, sign = idx._edge_info[edge_index]
        child = idx.heavy[block]
        if block not in idx.cycles:
            return sign * (idx._baseline_mass[child] + self._subtree_change(child))

        cycle, indices, _, _ = idx.cycles[block]
        if block in self._cycles:
            median, ports, offsets = self._cycles[block]
            shift = offsets[bisect_right(ports, edge_on_cycle)]
        else:
            pulse = self._subtree_change(child)
            port = indices[child]
            _, median = cycle.minimizer({0: -pulse, port: pulse})
            shift = -pulse if edge_on_cycle < port else 0
        return sign * (cycle.levels[edge_on_cycle] + shift - median)


class RebuildingTransport:
    """Online transfers with a fixed epoch length and a cached optimal cost.

    Each transfer injects amount at its source and withdraws it at its sink.
    Rebuilds take place synchronously, giving an amortized update bound.
    The default epoch length is ceil(sqrt(n) / ceil(log2(n + 2))).
    """

    def __init__(self, n, edges, baseline, epoch_length=None):
        from math import isqrt

        if not isinstance(n, int) or n < 1:
            raise ValueError("n must be a positive integer")
        if epoch_length is None:
            log_size = (n + 1).bit_length()
            ceil_sqrt = isqrt(n - 1) + 1
            epoch_length = (ceil_sqrt + log_size - 1) // log_size
        if not isinstance(epoch_length, int) or epoch_length < 1:
            raise ValueError("epoch_length must be a positive integer")
        self._n = n
        self._edges = tuple(edges)
        self._baseline = list(baseline)
        self._index = CactusTransport(n, self._edges, self._baseline)
        self.epoch_length = epoch_length
        self._pending = {}
        self._age = 0
        self.current_cost = self._index.baseline_cost

    def transfer(self, source, sink, amount=1):
        if not (isinstance(source, int) and isinstance(sink, int)
                and 0 <= source < self._n and 0 <= sink < self._n):
            raise ValueError("invalid transfer endpoints")
        if not isinstance(amount, int):
            raise ValueError("transfer amount must be an integer")
        if source == sink or amount == 0:
            return self.current_cost
        for v, delta in ((source, amount), (sink, -amount)):
            self._pending[v] = self._pending.get(v, 0) + delta
            if self._pending[v] == 0:
                del self._pending[v]
        self._age += 1
        if self._age == self.epoch_length:
            for v, delta in self._pending.items():
                self._baseline[v] += delta
            self._index = CactusTransport(self._n, self._edges, self._baseline)
            self._pending.clear()
            self._age = 0
            self.current_cost = self._index.baseline_cost
        else:
            self.current_cost = self._index.query(self._pending)
        return self.current_cost
