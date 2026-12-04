"""Persistent additive edge edits for the marked-path index.

PatchVersion(index) represents the unmodified DAG. v.add(u, w, delta)
returns a child, including when (u, w) was absent. The new weight is the
old total edge weight plus delta. Labels use the base topological order.
Run 'python patches.py' for a differential check against path enumeration.
"""

from dataclasses import dataclass
from functools import partial
from random import Random

from marked_paths import Histograms, PathIndex
from products import (
    karatsuba_convolution, schoolbook_convolution, schoolbook_product, tiled_strassen,
)


@dataclass(frozen=True)
class _Edit:
    source: int
    target: int
    delta: int
    previous: object


@dataclass(frozen=True)
class _Event:
    source: int
    target: int
    # A mark's tag is z-1. A patch's tag is its supplied integer.
    delta: object

    def tagged(self, coefficients):
        if self.delta is not None:
            return [self.delta * x for x in coefficients]
        return [(coefficients[d - 1] if d else 0) - x
                for d, x in enumerate(coefficients)]


def _solve(events, kernel, boundary, width, multiply):
    """Solve r_i=b_i+sum_{j>i} K_ij tag_j r_j on truncated polynomials."""
    rows = [[c] + [0] * (width - 1) for c in boundary]
    tagged = [None] * len(events)

    def solve(lo, hi):
        if hi <= lo:
            return
        if hi - lo == 1:
            tagged[lo] = events[lo].tagged(rows[lo])
            return
        mid = (lo + hi) // 2
        solve(mid, hi)
        # One scalar block times the already tagged coefficient panel.
        block = [row[mid:hi] for row in kernel[lo:mid]]
        correction = multiply(block, tagged[mid:hi])
        for i, addition in enumerate(correction, lo):
            for d, value in enumerate(addition):
                rows[i][d] += value
        solve(lo, mid)

    solve(0, len(events))
    return rows, tagged


@dataclass(frozen=True)
class PatchVersion:
    """Retained branches share the base index and their immutable edit tails."""

    index: PathIndex
    _head: object = None

    def add(self, u, v, delta):
        if not 0 <= u < v < self.index.n:
            raise ValueError("edge edits must respect the original topological order")
        return PatchVersion(self.index, _Edit(u, v, delta, self._head))

    def query(self, s, t, marks, max_hits=None, *, backend="schoolbook", threshold=32):
        if threshold < 1:
            raise ValueError("threshold must be positive")
        if backend == "schoolbook":
            multiply, convolve = schoolbook_product, schoolbook_convolution
        elif backend == "fast":
            multiply = partial(tiled_strassen, threshold=threshold)
            convolve = partial(karatsuba_convolution, threshold=threshold)
        else:
            raise ValueError("backend must be 'schoolbook' or 'fast'")
        marks = list(marks)
        n = self.index.n
        if not (0 <= s < n and 0 <= t < n):
            raise ValueError("endpoint out of range")
        if any(not 0 <= v < n for v in marks) or len(set(marks)) != len(marks):
            raise ValueError("invalid or duplicate mark")
        if max_hits is None:
            max_hits = len(marks)
        if not 0 <= max_hits <= len(marks):
            raise ValueError("max_hits must be between zero and the number of marks")
        width = max_hits + 1
        events = [_Event(v, v, None) for v in marks]
        edit = self._head
        while edit is not None:
            events.append(_Event(edit.source, edit.target, edit.delta))
            edit = edit.previous
        # The mark at u comes before every added edge leaving u. Other
        # same-start events are parallel alternatives, never consecutive.
        events.sort(key=lambda e: (e.source, e.target))
        m = len(events)
        paths = self.index.sums
        kernel = [[paths[e.target][f.source] if i < j else 0
                   for j, f in enumerate(events)] for i, e in enumerate(events)]
        a = [paths[s][e.source] for e in events]
        b = [paths[e.target][t] for e in events]
        right, tagged = _solve(events, kernel, b, width, multiply)
        reversed_kernel = [[kernel[m-1-j][m-1-i] for j in range(m)] for i in range(m)]
        left, _ = _solve(events[::-1], reversed_kernel, a[::-1], width, multiply)
        left.reverse()
        total = [paths[s][t]] + [0] * max_hits
        for c, row in zip(a, tagged):
            for d, value in enumerate(row):
                total[d] += c * value
        answer = Histograms(total, {}, {}, {})
        for e, prefix, suffix in zip(events, left, right):
            if e.delta is None:
                through = convolve(prefix, suffix)
                knockout = [x - (through[d - 1] if d else 0)
                            for d, x in enumerate(total)]
                answer.through[e.source] = through
                answer.knockout[e.source] = knockout
                answer.suppressed[e.source] = [x + y for x, y in zip(knockout, through)]
        return answer


def _brute(n, weights, s, t, marks, max_hits):
    """Enumerate routes of the concretely rebuilt graph, never using the index."""
    width = max_hits + 1
    def blanks():
        return {v: [0] * width for v in marks}
    out = Histograms([0] * width, blanks(), blanks(), blanks())

    def scan(v, weight, seen):
        if v in marks:
            seen = seen | {v}
        if v == t:
            d = len(seen)
            if d < width:
                out.total[d] += weight
            for u in marks:
                h = d - int(u in seen)
                if h < width:
                    out.suppressed[u][h] += weight
                    if u in seen:
                        out.through[u][h] += weight
                    else:
                        out.knockout[u][h] += weight
            return
        for w in range(v + 1, t + 1):
            c = weights.get((v, w), 0)
            if c:
                scan(w, weight * c, seen)

    scan(s, 1, set())
    return out


def verify():
    n = 6
    weights = {(0, 1): 2, (1, 2): -3, (2, 5): 1, (0, 5): 4}
    base = PathIndex(n, [(u, v, w) for (u, v), w in weights.items()])
    versions = [(PatchVersion(base), weights)]

    def branch(parent, u, v, delta):
        old, concrete = versions[parent]
        new_weights = concrete.copy()
        new_weights[u, v] = new_weights.get((u, v), 0) + delta
        versions.append((old.add(u, v, delta), new_weights))

    branch(0, 1, 3, 4)    # new edge
    branch(1, 3, 5, 2)    # touching patches
    branch(2, 1, 3, -4)   # cancellation
    branch(1, 1, 3, 7)    # repeat on a sibling
    branch(0, 0, 1, -2)   # remove a base edge
    branch(5, 0, 1, 0)    # retained no-op
    rng = Random(261203)
    for _ in range(15):
        u, v = sorted(rng.sample(range(n), 2))
        branch(rng.randrange(len(versions)), u, v, rng.randrange(-2, 3))
    count = 0
    for version, concrete in versions:
        for s in range(n):
            for t in range(n):
                for mask in (0, (1 << n) - 1, rng.randrange(1 << n)):
                    marks = {v for v in range(n) if mask >> v & 1}
                    for cap in sorted({0, len(marks), rng.randrange(len(marks) + 1)}):
                        got = version.query(s, t, marks, cap)
                        expected = _brute(n, concrete, s, t, marks, cap)
                        assert got == expected, (s, t, marks, cap, got, expected)
                        if count % 50 == 0:
                            assert version.query(s, t, marks, cap, backend="fast",
                                                 threshold=1) == expected
                        count += 1
    print(f"Patch verification passed: {count} exact comparisons across {len(versions)} versions.")


if __name__ == "__main__":
    verify()
