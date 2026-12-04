"""Exact uncapped two-shortcut transshipment on a preprocessed balanced tree.

All numerical inputs may be Python ints or fractions.Fraction. A positive
shortcut flow is directed from its first endpoint to its second endpoint.
"""

from bisect import bisect_right
from dataclasses import dataclass
from itertools import combinations
from math import inf


@dataclass(frozen=True)
class Answer:
    cost: object
    first_flow: object
    second_flow: object
    dual: object


class _Group:
    """A signed sum of persistent measure roots plus a shortcut atom at zero."""

    def __init__(self, index, root_terms, atom):
        self.index = index
        self.terms = root_terms
        self.atom = atom
        self.weight = atom + sum(s * index._nodes[v][2] for v, s in root_terms)
        self.moment = sum(s * index._nodes[v][3] for v, s in root_terms)

    def prefix(self, cutoff):
        """Weight and weighted first moment at sites with rank < cutoff."""
        total_w = self.atom if self.index._zero_rank < cutoff else 0
        total_m = 0
        nodes = self.index._nodes
        for root, sign in self.terms:
            v, low, high = root, 0, len(self.index._keys)
            while v and low < cutoff:
                left, right, weight, moment = nodes[v]
                if high <= cutoff:
                    total_w += sign * weight
                    total_m += sign * moment
                    break
                mid = (low + high) // 2
                if cutoff <= mid:
                    high, v = mid, left
                else:
                    total_w += sign * nodes[left][2]
                    total_m += sign * nodes[left][3]
                    low, v = mid, right
        return total_w, total_m

    def value(self, x):
        left_w, left_m = self.prefix(bisect_right(self.index._keys, x))
        return x * (2 * left_w - self.weight) + self.moment - 2 * left_m

    def _quantile(self, twice_target, strict):
        """First site with twice its cumulative mass >= target (or > target)."""
        index = self.index
        low, high = 0, len(index._keys)
        terms = self.terms
        while high - low > 1:
            mid = (low + high) // 2
            left_mass = self.atom if low <= index._zero_rank < mid else 0
            left_mass += sum(s * index._nodes[index._nodes[v][0]][2] for v, s in terms)
            twice_left = 2 * left_mass
            if twice_left > twice_target or (not strict and twice_left == twice_target):
                terms = [(index._nodes[v][0], s) for v, s in terms]
                high = mid
            else:
                twice_target -= twice_left
                terms = [(index._nodes[v][1], s) for v, s in terms]
                low = mid
        return index._keys[low]

    def inverse_slope(self, slope):
        """All x with slope in the subdifferential, as a closed interval."""
        target = self.weight + slope
        low = -inf if target == 0 else self._quantile(target, strict=False)
        high = inf if target == 2 * self.weight else self._quantile(target, strict=True)
        return low, high


def _joint_optimum(f, g, h):
    """Solve min F(x)+G(y)+H(x+y) by searching three implicit slope arrays."""
    cap = min(f.weight, g.weight, h.weight)

    def inspect(slope):
        if slope < -cap:
            return -1, None
        if slope > cap:
            return 1, None
        a, b = f.inverse_slope(-slope)
        c, d = g.inverse_slope(-slope)
        e, k = h.inverse_slope(slope)
        lower_sum = -inf if a == -inf or c == -inf else a + c
        upper_sum = inf if b == inf or d == inf else b + d
        if lower_sum > k:
            return -1, None
        if upper_sum < e:
            return 1, None
        # Project zero onto the feasible intervals. Handle rays symbolically
        # so even huge exact rationals never enter floating-point arithmetic.
        z = max(lower_sum, e, min(0, upper_sum, k))
        lower_x = -inf if d == inf else z - d
        upper_x = inf if c == -inf else z - c
        x = max(a, lower_x, min(0, b, upper_x))
        return 0, (x, z - x, slope)

    for slope in (-cap, cap):
        _, answer = inspect(slope)
        if answer is not None:
            return answer
    length = len(f.index._keys)
    for group, increasing in ((f, False), (g, False), (h, True)):
        low, high = 0, length
        while low < high:
            mid = (low + high) // 2
            rank = mid if increasing else length - 1 - mid
            cumulative, _ = group.prefix(rank + 1)
            slope = 2 * cumulative - group.weight
            if not increasing:
                slope = -slope
            direction, answer = inspect(slope)
            if answer is not None:
                return answer
            if direction < 0:
                low = mid + 1
            else:
                high = mid
    raise AssertionError("a dual optimum must occur at an endpoint or slope breakpoint")


def two_shortcuts(index, first, second):
    """Solve a fresh two-shortcut scenario using an existing TreeOracle.

    first and second are (source, destination, nonnegative price) triples.
    The returned dual uses the shared-path sign normalization described in
    the paper; the two signed flows use the original endpoint directions.
    """
    u, v, p = first
    s, t, q = second
    endpoints = (u, v, s, t)
    if any(not 0 <= endpoint < index.n for endpoint in endpoints):
        raise ValueError("bad shortcut endpoint")
    if p < 0 or q < 0:
        raise ValueError("negative shortcut price")

    # Virtual tree: every interior of a resulting chain contains neither
    # an endpoint nor a branch separating endpoints.
    marks = {index.root, *endpoints}
    marks.update(index.lca(a, b) for a, b in combinations(endpoints, 2))
    ordered = sorted(marks, key=index.tin.__getitem__)
    stack = [ordered[0]]
    pieces = []
    for child in ordered[1:]:
        while not index.ancestor(stack[-1], child):
            stack.pop()
        alpha = int(index.ancestor(child, v)) - int(index.ancestor(child, u))
        beta = int(index.ancestor(child, t)) - int(index.ancestor(child, s))
        if alpha or beta:
            pieces.append((stack[-1], child, alpha, beta))
        stack.append(child)

    flip = next((a * b for _, _, a, b in pieces if a and b), 1)
    f_terms, g_terms, h_terms = [], [], []
    for top, bottom, alpha, beta_original in pieces:
        beta = flip * beta_original
        if alpha and beta:
            assert alpha == beta  # intersection of two tree paths is a path
            terms, coefficient = h_terms, alpha
        elif alpha:
            terms, coefficient = f_terms, alpha
        else:
            terms, coefficient = g_terms, beta
        # |b + coefficient*x| has its breakpoint at -coefficient*b.
        roots = index._minus if coefficient > 0 else index._plus
        terms.extend(((roots[bottom], 1), (roots[top], -1)))
    f = _Group(index, f_terms, p)
    g = _Group(index, g_terms, q)
    h = _Group(index, h_terms, 0)
    x, y, dual = _joint_optimum(f, g, h)
    original = f.value(0) + g.value(0) + h.value(0)
    updated = f.value(x) + g.value(y) + h.value(x + y)
    return Answer(index.base_cost + updated - original, x, flip * y, dual)
