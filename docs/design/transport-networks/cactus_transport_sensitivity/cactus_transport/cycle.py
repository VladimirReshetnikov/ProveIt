"""Exact transport costs on one weighted cycle.

Edge i runs clockwise from i to (i + 1) % m. The baseline level of this
edge is any feasible clockwise flow, up to a common additive constant.
"""

from bisect import bisect_left, bisect_right
from itertools import groupby


class _RangeLevels:
    """Prefix roots of a persistent segment tree on the distinct flow levels.

    Each subtree stores (left, right, record count, total length, first
    moment). Subtract the roots of prefixes r and l to obtain all three
    aggregates on any requested slice [l,r).
    """

    def __init__(self, levels, weights):
        self.keys = tuple(key for key, _ in groupby(sorted(levels)))
        self.nodes = [(0, 0, 0, 0, 0)]
        self.roots = [0]
        for level, weight in zip(levels, weights):
            position = bisect_left(self.keys, level)
            root = self._insert(self.roots[-1], 0, len(self.keys), position, weight, level * weight)
            self.roots.append(root)

    def _insert(self, old, lo, hi, position, weight, moment):
        left, right, count, mass, first_moment = self.nodes[old]
        if hi - lo > 1:
            mid = (lo + hi) // 2
            if position < mid:
                left = self._insert(left, lo, mid, position, weight, moment)
            else:
                right = self._insert(right, mid, hi, position, weight, moment)
        new = len(self.nodes)
        self.nodes.append((left, right, count + 1, mass + weight, first_moment + moment))
        return new

    def select(self, start, stop, k):
        """Zero-based order statistic by record count on the arc [start,stop)."""
        before = self.roots[start]
        after = self.roots[stop]
        lo, hi = 0, len(self.keys)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            left_before, right_before = self.nodes[before][:2]
            left_after, right_after = self.nodes[after][:2]
            count = self.nodes[left_after][2] - self.nodes[left_before][2]
            if k < count:
                before, after, hi = left_before, left_after, mid
            else:
                before, after, lo = right_before, right_after, mid
                k -= count
        return self.keys[lo]

    def cuts(self, start, stop, center):
        """Return count and weight below/through center, plus L1 cost at center."""
        before = self.roots[start]
        after = self.roots[stop]
        total_count = stop - start
        total_mass = self.nodes[after][3] - self.nodes[before][3]
        total_moment = self.nodes[after][4] - self.nodes[before][4]

        index = bisect_left(self.keys, center)
        if index == len(self.keys):
            return total_count, total_count, total_mass, total_mass, center * total_mass - total_moment

        count = mass = moment = 0
        lo, hi = 0, len(self.keys)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            left_before, right_before = self.nodes[before][:2]
            left_after, right_after = self.nodes[after][:2]
            if index < mid:
                before, after, hi = left_before, left_after, mid
            else:
                pre, post = self.nodes[left_before], self.nodes[left_after]
                count += post[2] - pre[2]
                mass += post[3] - pre[3]
                moment += post[4] - pre[4]
                before, after, lo = right_before, right_after, mid

        equal_count = equal_mass = 0
        if self.keys[index] == center:
            equal_count = self.nodes[after][2] - self.nodes[before][2]
            equal_mass = self.nodes[after][3] - self.nodes[before][3]
        deviation = center * (2 * mass - total_mass) + total_moment - 2 * moment
        return count, count + equal_count, mass, mass + equal_mass, deviation

    def minimum(self, arcs):
        """Minimize the weighted L1 cost for O(p+1) shifted arcs.

        Each arc is (start, stop, shift). Candidate deletion uses record
        counts, while the optimality test uses edge lengths. At least a
        quarter of all live candidates disappear after an unsuccessful
        pivot, even with repeated levels and arbitrary positive lengths.
        """
        total_mass = self.nodes[self.roots[-1]][3]
        live = [(0, stop - start) for start, stop, _ in arcs]
        while True:
            midpoints = []
            live_count = 0
            for (start, stop, shift), (lo, hi) in zip(arcs, live):
                if lo < hi:
                    size = hi - lo
                    middle = self.select(start, stop, (lo + hi - 1) // 2) + shift
                    midpoints.append((middle, size))
                    live_count += size
            if not midpoints:
                raise AssertionError("weighted median invariant")

            seen = 0
            for pivot, size in sorted(midpoints):
                seen += size
                if 2 * seen >= live_count:
                    break

            cuts = []
            below = through = cost = 0
            for start, stop, shift in arcs:
                left, right, below_mass, through_mass, deviation = self.cuts(start, stop, pivot - shift)
                cuts.append((left, right))
                below += below_mass
                through += through_mass
                cost += deviation
            if 2 * below <= total_mass <= 2 * through:
                return cost, pivot
            if 2 * below > total_mass:
                live = [(lo, min(hi, left)) for (lo, hi), (left, _) in zip(live, cuts)]
            else:
                live = [(max(lo, right), hi) for (lo, hi), (_, right) in zip(live, cuts)]


def _quantile_steps(records):
    """Piecewise-constant inverse derivative of sum w*abs(x-level).

    For a slope strictly between consecutive slope endpoints, the inverse
    is the corresponding level. Repeated levels may occupy adjacent steps.
    """
    records.sort()
    width = sum(w for _, w in records)
    left = -width
    starts = []
    values = []
    for level, weight in records:
        starts.append(left)
        values.append(level)
        left += 2 * weight
    return width, starts, values


class Cycle:
    """Preprocessed weighted cycle with arbitrary signed baseline edge flows."""

    def __init__(self, weights, levels):
        self.weights = tuple(weights)
        self.levels = tuple(levels)
        self.size = len(self.weights)
        if self.size < 2 or self.size != len(self.levels):
            raise ValueError("a cycle needs equally long edge and level arrays of length >= 2")
        if any(not isinstance(w, int) or w <= 0 for w in self.weights):
            raise ValueError("edge lengths must be positive integers")
        if any(not isinstance(a, int) for a in self.levels):
            raise ValueError("flow levels must be integers")

        self._ranges = _RangeLevels(self.levels, self.weights)
        self._at_zero, self._median_at_zero = self._ranges.minimum([(0, self.size, 0)])

    def cost(self, changes):
        """Cost after adding balanced per-vertex supplies (positive = source).

        Changes is a mapping from vertex indices to signed integer supplies.
        Cost includes the baseline. The baseline and all range roots are immutable.
        """
        return self.minimizer(changes)[0]

    def minimizer(self, changes):
        """Return (optimal cost, weighted median of the shifted edge levels)."""
        if any(not isinstance(i, int) or not 0 <= i < self.size for i in changes):
            raise ValueError("vertex index outside the cycle")
        if any(not isinstance(v, int) for v in changes.values()):
            raise ValueError("supply changes must be integers")
        if sum(changes.values()) != 0:
            raise ValueError("cycle supplies must sum to zero")
        events = sorted((i, v) for i, v in changes.items() if v)
        if not events:
            return self._at_zero, self._median_at_zero

        arcs = []
        left = offset = 0
        for i, value in events:
            if left < i:
                arcs.append((left, i, offset))
            left = i
            offset += value
        arcs.append((left, self.size, offset))
        return self._ranges.minimum(arcs)

    def profile(self, sink, source):
        """Return (cost at 0, leftmost slope, sorted (position, slope jump)).

        The argument t injects +t at source and -t at sink. All positions,
        slope jumps and the intercept are exact integers. This construction
        is a preprocessing operation, taking O(m log m) time on m edges.
        """
        if not (0 <= source < self.size and 0 <= sink < self.size):
            raise ValueError("vertex index outside the cycle")
        if source == sink:
            return self._at_zero, 0, ()

        # If c is the common circulation, every edge on the source-to-sink
        # arc gets a shift t. With u=t-c and v=c, minimize F(u)+G(v)
        # subject to u+v=t. F has sites -level on the arc, G sites +level
        # off the arc. A common slope s adds their inverse-derivative sites.
        reflected_arc = []
        other_arc = []
        extent = (sink - source) % self.size
        for i, (level, weight) in enumerate(zip(self.levels, self.weights)):
            if (i - source) % self.size < extent:
                reflected_arc.append((-level, weight))
            else:
                other_arc.append((level, weight))

        wa, a_starts, a_values = _quantile_steps(reflected_arc)
        wb, b_starts, b_values = _quantile_steps(other_arc)
        limit = min(wa, wb)
        boundaries = [-limit, limit]
        boundaries.extend(s for s in a_starts if -limit < s < limit)
        boundaries.extend(s for s in b_starts if -limit < s < limit)
        boundaries.sort()

        # Throughout [lo,hi] in slope space the sum of sites is fixed. The
        # optimized profile therefore has a slope jump hi-lo at that sum.
        jumps = []
        for lo, hi in zip(boundaries, boundaries[1:]):
            if hi == lo:
                continue
            u = a_values[bisect_right(a_starts, lo) - 1]
            v = b_values[bisect_right(b_starts, lo) - 1]
            position = u + v
            if jumps and position == jumps[-1][0]:
                jumps[-1] = (position, jumps[-1][1] + hi - lo)
            else:
                jumps.append((position, hi - lo))
        return self._at_zero, -limit, tuple(jumps)
