"""DriftTree: exact, persistent arrays indexed by canonical discrete curvature.

The numerical domain is Python ``int`` and ``fractions.Fraction``.  No floating
point fingerprints or probabilistic equality tests are used.  Hash tables only
select candidate exact keys: collisions never affect results.  The expected
dictionary-cost model is an assumption of the paper, not a worst-case guarantee
for Python's built-in dictionary.  The arena intentionally retains its nodes.

All versions in one arena have the same length.  Versions can be updated in any
order.  Copying is aligned: positions do not move.  Complexity is measured in
exact scalar operations; large integer bit costs are additional.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

Scalar = int | Fraction


def _scalar(value: Scalar) -> Scalar:
    if not isinstance(value, (int, Fraction)) or isinstance(value, bool):
        raise TypeError("Values must be exact integers or fractions.Fraction.")
    return value


def _s1(m: int) -> int:
    return m * (m + 1) // 2


def _s2(m: int) -> int:
    return m * (m + 1) * (2 * m + 1) // 6


@dataclass(frozen=True, slots=True)
class Summary:
    """Local-coordinate response of a block of second differences.

    With zero incoming position and velocity, ``R`` is final velocity, ``T``
    final position, ``U`` the sum of emitted positions, ``V`` their sum weighted
    by local indices 1,...,m, and ``W`` their sum of squares.
    """

    m: int
    R: Scalar = 0
    T: Scalar = 0
    U: Scalar = 0
    V: Scalar = 0
    W: Scalar = 0


EMPTY = Summary(0)


def _join_summary(left: Summary, right: Summary) -> Summary:
    if left.m == 0:
        return right
    if right.m == 0:
        return left
    m, t = left.m, right.m
    s1, s2 = _s1(t), _s2(t)
    return Summary(
        m + t,
        left.R + right.R,
        left.T + t * left.R + right.T,
        left.U + t * left.T + s1 * left.R + right.U,
        left.V + (m * t + s1) * left.T
        + (m * s1 + s2) * left.R + m * right.U + right.V,
        left.W + t * left.T * left.T + 2 * s1 * left.T * left.R
        + s2 * left.R * left.R + 2 * left.T * right.U
        + 2 * left.R * right.V + right.W,
    )


@dataclass(frozen=True, slots=True, eq=False)
class _Node:
    uid: int
    height: int
    summary: Summary
    left: _Node | None = None
    right: _Node | None = None
    value: Scalar | None = None


@dataclass(slots=True)
class Work:
    """Cumulative structural work; scalar arithmetic and output are not counted.

    ``node_visits`` counts inspected source nodes, including reused roots.
    ``interner_calls`` counts exact constructor lookups; ``nodes_created`` counts
    only previously absent nodes.  These are algorithmic probes, not timings.
    """

    node_visits: int = 0
    interner_calls: int = 0
    nodes_created: int = 0

    def as_dict(self) -> dict[str, int]:
        return {"node_visits": self.node_visits,
                "interner_calls": self.interner_calls,
                "nodes_created": self.nodes_created}


@dataclass(frozen=True, slots=True)
class _CollisionKey:
    """Test-only key wrapper forcing every hash into the same bucket."""

    data: tuple

    def __hash__(self) -> int:
        return 0


@dataclass(frozen=True, slots=True)
class AffinePiece:
    """On [start,end), the difference is intercept + slope * position.

    Pieces are curvature-event spans.  They are not asserted to be a minimum
    segmentation into affine intervals: singleton spans can have several
    equivalent affine descriptions.
    """

    start: int
    end: int
    intercept: Scalar
    slope: Scalar

    def value(self, position: int) -> Scalar:
        return self.intercept + self.slope * position


@dataclass(frozen=True, slots=True)
class DifferenceStatistics:
    count: int
    signed_sum: Scalar
    absolute_sum: Scalar
    squared_sum: Scalar
    maximum_absolute: Scalar


@dataclass(frozen=True, slots=True)
class MergeResult:
    version: DriftTree
    conflicts: tuple[tuple[int, int], ...]
    conflict_count: int


class DriftArena:
    """Canonical-node manager for one fixed array length.

    Construction and structural updates use exact interning.  The standard
    expected O(1)-per-dictionary-operation assumption gives expected O(log n)
    interval edits.  Queries do not consult the interning dictionary.

    ``force_hash_collisions`` is an adversarial correctness-test option.  It
    deliberately destroys hash-table performance while preserving exactness.
    """

    def __init__(self, length: int, *, force_hash_collisions: bool = False):
        if not isinstance(length, int) or isinstance(length, bool) or length < 0:
            raise ValueError("Length must be a nonnegative integer.")
        self.n = length
        self.height = max(0, (max(1, length) - 1).bit_length())
        self.capacity = 1 << self.height
        self._force_collisions = force_hash_collisions
        self._table: dict[tuple | _CollisionKey, _Node] = {}
        self.work = Work()
        zero = self._leaf(0)
        self._zeros = [zero]
        for _ in range(self.height):
            zero = self._branch(zero, zero)
            self._zeros.append(zero)

    @property
    def interned_node_count(self) -> int:
        return len(self._table)

    def reset_work(self) -> None:
        self.work = Work()

    def _key(self, data: tuple) -> tuple | _CollisionKey:
        return _CollisionKey(data) if self._force_collisions else data

    def _leaf(self, value: Scalar) -> _Node:
        self.work.interner_calls += 1
        key = self._key(("leaf", value))
        found = self._table.get(key)
        if found is not None:
            return found
        node = _Node(len(self._table), 0,
                     Summary(1, value, value, value, value, value * value),
                     value=value)
        self._table[key] = node
        self.work.nodes_created += 1
        return node

    def _branch(self, left: _Node, right: _Node) -> _Node:
        if left.height != right.height:
            raise AssertionError("Canonical midpoint children have unequal height.")
        self.work.interner_calls += 1
        height = left.height + 1
        key = self._key(("branch", height, left.uid, right.uid))
        found = self._table.get(key)
        if found is not None:
            return found
        node = _Node(len(self._table), height,
                     _join_summary(left.summary, right.summary), left, right)
        self._table[key] = node
        self.work.nodes_created += 1
        return node

    def _check(self, *versions: DriftTree) -> None:
        if any(v.arena is not self for v in versions):
            raise ValueError("All operands must belong to the same arena.")

    def from_affine(self, intercept: Scalar = 0, slope: Scalar = 0) -> DriftTree:
        intercept, slope = _scalar(intercept), _scalar(slope)
        return DriftTree(self, intercept if self.n else 0,
                         slope if self.n >= 2 else 0, self._zeros[self.height])

    def from_values(self, values: Iterable[Scalar]) -> DriftTree:
        values = [_scalar(v) for v in values]
        if len(values) != self.n:
            raise ValueError("Input length differs from the arena length.")
        q = [0] * self.capacity
        for i in range(2, self.n):
            q[i] = values[i] - 2 * values[i - 1] + values[i - 2]
        level = [self._leaf(value) for value in q]
        while len(level) > 1:
            level = [self._branch(level[i], level[i + 1])
                     for i in range(0, len(level), 2)]
        return DriftTree(self, values[0] if self.n else 0,
                         values[1] - values[0] if self.n >= 2 else 0, level[0])

    def _add_innovations(self, root: _Node,
                         updates: dict[int, Scalar]) -> _Node:
        points = sorted(p for p, delta in updates.items() if delta != 0)
        if not points:
            return root

        def visit(node: _Node, lo: int, hi: int, begin: int, end: int) -> _Node:
            self.work.node_visits += 1
            if begin == end:
                return node
            if hi - lo == 1:
                assert node.value is not None
                return self._leaf(node.value + updates[lo])
            mid = (lo + hi) // 2
            split = bisect_left(points, mid, begin, end)
            assert node.left is not None and node.right is not None
            left = visit(node.left, lo, mid, begin, split) if begin < split else node.left
            right = visit(node.right, mid, hi, split, end) if split < end else node.right
            return self._branch(left, right)

        return visit(root, 0, self.capacity, 0, len(points))

    def _prefix(self, root: _Node, length: int) -> Summary:
        def visit(node: _Node, lo: int, hi: int) -> Summary:
            self.work.node_visits += 1
            if length <= lo:
                return EMPTY
            if hi <= length:
                return node.summary
            mid = (lo + hi) // 2
            assert node.left is not None and node.right is not None
            if length <= mid:
                return visit(node.left, lo, mid)
            return _join_summary(node.left.summary, visit(node.right, mid, hi))

        return visit(root, 0, self.capacity) if length else EMPTY

    def _prefix_many(self, root: _Node, lengths: Sequence[int]) -> dict[int, Summary]:
        """Sorted multipoint prefix search, visiting the union of search paths."""
        # Preserve the linear preparation bound for the already sorted unique
        # lists used by batch selection.  Unsorted public input pays sorting.
        targets = list(lengths)
        if any(a >= b for a, b in zip(targets, targets[1:])):
            targets = sorted(set(targets))
        answer: dict[int, Summary] = {}
        if not targets:
            return answer
        if targets[0] < 1 or targets[-1] > self.n:
            raise IndexError("Prefix lengths must be in 1,...,n.")

        def visit(node: _Node, lo: int, hi: int, begin: int, end: int,
                  before: Summary) -> None:
            self.work.node_visits += 1
            if begin == end:
                return
            if targets[begin] == hi:
                assert end == begin + 1
                answer[hi] = _join_summary(before, node.summary)
                return
            if hi - lo == 1:
                answer[hi] = _join_summary(before, node.summary)
                return
            mid = (lo + hi) // 2
            split = bisect_right(targets, mid, begin, end)
            assert node.left is not None and node.right is not None
            if begin < split:
                visit(node.left, lo, mid, begin, split, before)
            if split < end:
                visit(node.right, mid, hi, split, end,
                      _join_summary(before, node.left.summary))

        visit(root, 0, self.capacity, 0, len(targets), EMPTY)
        return answer

    def select(self, sources: Sequence[DriftTree],
               pieces: Sequence[tuple[int, int, int]]) -> DriftTree:
        """Select one source at each interval, with one shared boundary traversal.

        ``pieces`` is a sorted exact partition of [0,n) into (start,end,source).
        With a fixed number of sources and a coalesced list having q switches,
        this uses O(1 + q log(1+n/q)) structural work for q>0, and O(1) for q=0.
        Reading an uncoalesced list additionally costs its original length.
        Curvature at switch positions b,b+1 is repaired explicitly.  It is not
        implemented as q independent range-copy operations.
        """
        if not sources:
            raise ValueError("Selection needs at least one source.")
        self._check(*sources)
        normalized: list[tuple[int, int, int]] = []
        cursor = 0
        for lo, hi, source in pieces:
            if lo != cursor or not lo <= hi <= self.n or not 0 <= source < len(sources):
                raise ValueError("Pieces must partition [0,n) in sorted order.")
            cursor = hi
            if lo == hi:
                continue
            if normalized and normalized[-1][2] == source:
                old_lo, _, _ = normalized[-1]
                normalized[-1] = (old_lo, hi, source)
            else:
                normalized.append((lo, hi, source))
        if cursor != self.n:
            raise ValueError("Pieces must cover the array exactly.")
        if self.n == 0:
            return sources[0]
        if len(normalized) == 1:
            return sources[normalized[0][2]]
        ends = [p[1] for p in normalized]
        labels = [p[2] for p in normalized]

        # Fixed-width neighborhoods of sorted switches merge in linear time;
        # sorting an arbitrary set here would add an unwanted q log q term.
        repair_positions: list[int] = []
        positions = list(range(min(2, self.n)))
        for boundary in ends[:-1]:
            for i in (boundary, boundary + 1):
                if 2 <= i < self.n and (not repair_positions or i > repair_positions[-1]):
                    repair_positions.append(i)
            for p in range(max(0, boundary - 2), min(self.n, boundary + 2)):
                if not positions or p > positions[-1]:
                    positions.append(p)
        requested: list[list[int]] = [[] for _ in sources]
        label_index = 0
        for position in positions:
            while position >= ends[label_index]:
                label_index += 1
            requested[labels[label_index]].append(position)
        values = [source.values_at(points)
                  for source, points in zip(sources, requested)]
        selected_values = {position: value for source_values in values
                           for position, value in source_values.items()}
        repaired = {i: selected_values[i] - 2 * selected_values[i - 1]
                    + selected_values[i - 2] for i in repair_positions}
        extended_ends = ends[:-1] + [self.capacity]

        def assemble(nodes: tuple[_Node, ...], lo: int, hi: int,
                     begin: int, end: int, first_label: int, last_label: int) -> _Node:
            self.work.node_visits += len(nodes)
            if begin == end:
                if first_label == last_label:
                    return nodes[labels[first_label]]
                if all(node is nodes[0] for node in nodes[1:]):
                    return nodes[0]
            if hi - lo == 1:
                return self._leaf(repaired[lo])
            mid = (lo + hi) // 2
            split = bisect_left(repair_positions, mid, begin, end)
            lefts = tuple(node.left for node in nodes)
            rights = tuple(node.right for node in nodes)
            assert all(node is not None for node in lefts + rights)
            # Binary searches are restricted to this node's label subrange.
            # Summed over the traversal, their cost is O(1+q log(1+n/q)),
            # rather than one full O(log q) search for every visited tree node.
            left_last = bisect_left(extended_ends, mid, first_label, last_label + 1)
            right_first = bisect_right(extended_ends, mid, first_label, last_label + 1)
            left = assemble(lefts, lo, mid, begin, split, first_label, left_last)
            right = assemble(rights, mid, hi, split, end, right_first, last_label)
            return self._branch(left, right)

        root = assemble(tuple(source.root for source in sources), 0, self.capacity,
                        0, len(repair_positions), 0, len(labels) - 1)
        a = selected_values[0]
        b = selected_values[1] - a if self.n >= 2 else 0
        return DriftTree(self, a, b, root)

    def affine_combine(self, sources: Sequence[DriftTree],
                       weights: Sequence[Scalar]) -> DriftTree:
        """Pointwise affine combination, with weights summing exactly to one.

        For a fixed number of sources, recurse only where their curvature
        differs.  In particular, blend(A,B,t) and L+R-base preserve all identical
        curvature subtrees and cost O(1+k log(1+n/k)) structural operations.
        """
        if not sources or len(sources) != len(weights):
            raise ValueError("Need equally many sources and weights.")
        self._check(*sources)
        weights = [_scalar(w) for w in weights]
        if sum(weights) != 1:
            raise ValueError("Affine-combination weights must sum to one.")
        live = [(source, weight) for source, weight in zip(sources, weights) if weight != 0]
        sources = [pair[0] for pair in live]
        weights = [pair[1] for pair in live]
        if len(sources) == 1:
            return sources[0]

        def visit(nodes: tuple[_Node, ...]) -> _Node:
            self.work.node_visits += len(nodes)
            if all(node is nodes[0] for node in nodes[1:]):
                return nodes[0]
            if nodes[0].height == 0:
                return self._leaf(sum(weight * node.value
                                      for weight, node in zip(weights, nodes)))
            return self._branch(visit(tuple(node.left for node in nodes)),
                                visit(tuple(node.right for node in nodes)))

        root = visit(tuple(source.root for source in sources))
        return DriftTree(self, sum(w * v.a for w, v in zip(weights, sources)),
                         sum(w * v.b for w, v in zip(weights, sources)), root)

    def merge(self, base: DriftTree, left: DriftTree, right: DriftTree,
              *, conflict: str = "base") -> MergeResult:
        """Exact value-based three-way merge with explicit conflict resolution.

        If one side equals base, choose the other.  If both sides agree, choose
        that value.  Otherwise report a conflict and choose ``base``, ``left``
        or ``right`` according to the named policy.  Conflicts are maximal
        half-open integer-index intervals.  All comparisons are exact.
        """
        self._check(base, left, right)
        if conflict not in {"base", "left", "right"}:
            raise ValueError("Conflict policy must be base, left or right.")
        if self.n == 0:
            return MergeResult(base, (), 0)
        lp, rp = base.affine_diff(left), base.affine_diff(right)
        li = ri = 0
        pos = 0
        selections: list[tuple[int, int, int]] = []
        conflicts: list[tuple[int, int]] = []
        conflict_label = {"base": 0, "left": 1, "right": 2}[conflict]
        while pos < self.n:
            lpiece, rpiece = lp[li], rp[ri]
            end = min(lpiece.end, rpiece.end)
            cuts = {pos, end}
            for intercept, slope in (
                (lpiece.intercept, lpiece.slope),
                (rpiece.intercept, rpiece.slope),
                (lpiece.intercept - rpiece.intercept, lpiece.slope - rpiece.slope),
            ):
                root = _integer_zero(intercept, slope)
                if root is not None and pos <= root < end:
                    cuts.add(root)
                    cuts.add(root + 1)
            ordered = sorted(cuts)
            for lo, hi in zip(ordered, ordered[1:]):
                if lo == hi:
                    continue
                ld, rd = lpiece.value(lo), rpiece.value(lo)
                if ld == 0:
                    chosen = 2
                elif rd == 0 or ld == rd:
                    chosen = 1
                else:
                    chosen = conflict_label
                    if conflicts and conflicts[-1][1] == lo:
                        conflicts[-1] = (conflicts[-1][0], hi)
                    else:
                        conflicts.append((lo, hi))
                selections.append((lo, hi, chosen))
            pos = end
            if pos == lpiece.end:
                li += 1
            if pos == rpiece.end:
                ri += 1
        version = self.select([base, left, right], selections)
        return MergeResult(version, tuple(conflicts), sum(hi - lo for lo, hi in conflicts))


@dataclass(frozen=True, slots=True, eq=False)
class DriftTree:
    """An immutable array version; construct through its arena."""

    arena: DriftArena
    a: Scalar
    b: Scalar
    root: _Node

    def __len__(self) -> int:
        return self.arena.n

    def _range(self, start: int, end: int) -> None:
        if not 0 <= start <= end <= len(self):
            raise IndexError("Expected 0 <= start <= end <= n.")

    def value(self, position: int) -> Scalar:
        if not 0 <= position < len(self):
            raise IndexError("Position is outside the array.")
        summary = self.arena._prefix(self.root, position + 1)
        return self.a + position * self.b + summary.T

    def __getitem__(self, position: int) -> Scalar:
        return self.value(position)

    def values_at(self, positions: Sequence[int]) -> dict[int, Scalar]:
        """Read positions together; sorted distinct input avoids sorting cost.

        For t sorted distinct positions the search uses
        O(1+t log(1+n/t)) work.  Arbitrary order adds O(t log t) preparation.
        """
        if any(not 0 <= p < len(self) for p in positions):
            raise IndexError("Position is outside the array.")
        prefixes = self.arena._prefix_many(self.root, [p + 1 for p in positions])
        return {p: self.a + p * self.b + prefixes[p + 1].T for p in positions}

    def to_list(self) -> list[Scalar]:
        """Linear output traversal, including the padded zero tail internally."""
        output: list[Scalar] = []
        position, velocity = self.a - self.b, self.b

        def visit(node: _Node, lo: int, hi: int) -> None:
            nonlocal position, velocity
            if lo >= len(self):
                return
            self.arena.work.node_visits += 1
            if hi - lo == 1:
                velocity += node.value
                position += velocity
                output.append(position)
                return
            mid = (lo + hi) // 2
            visit(node.left, lo, mid)
            visit(node.right, mid, hi)

        visit(self.root, 0, self.arena.capacity)
        return output

    def equal(self, other: DriftTree) -> bool:
        self.arena._check(other)
        return self.a == other.a and self.b == other.b and self.root is other.root

    def same_curvature(self, other: DriftTree) -> bool:
        """True iff the two arrays differ by one affine trend, in O(1)."""
        self.arena._check(other)
        return self.root is other.root

    def add_trend(self, intercept: Scalar, slope: Scalar = 0) -> DriftTree:
        intercept, slope = _scalar(intercept), _scalar(slope)
        if len(self) == 0:
            return self
        return DriftTree(self.arena, self.a + intercept,
                         self.b + slope if len(self) >= 2 else 0, self.root)

    def add_affine(self, start: int, end: int,
                   intercept: Scalar, slope: Scalar = 0) -> DriftTree:
        """Add intercept+slope*i to each index i in [start,end)."""
        self._range(start, end)
        intercept, slope = _scalar(intercept), _scalar(slope)
        if start == end or (intercept == 0 and slope == 0):
            return self
        if start == 0 and end == len(self):
            return self.add_trend(intercept, slope)

        def delta(i: int) -> Scalar:
            return intercept + slope * i if start <= i < end else 0

        updates = {i: delta(i) - 2 * delta(i - 1) + delta(i - 2)
                   for i in {start, start + 1, end, end + 1}
                   if 2 <= i < len(self)}
        root = self.arena._add_innovations(self.root, updates)
        return DriftTree(self.arena, self.a + delta(0),
                         self.b + delta(1) - delta(0) if len(self) >= 2 else 0, root)

    def copy_from(self, source: DriftTree, start: int, end: int) -> DriftTree:
        """Aligned copy of source[start:end], retaining all old versions."""
        self.arena._check(source)
        self._range(start, end)
        if start == end:
            return self
        return self.arena.select([self, source],
                                 [(0, start, 0), (start, end, 1), (end, len(self), 0)])

    def assign_affine(self, start: int, end: int,
                      intercept: Scalar, slope: Scalar = 0) -> DriftTree:
        self._range(start, end)
        affine = self.arena.from_affine(intercept, slope)
        return self.copy_from(affine, start, end)

    def set(self, position: int, value: Scalar) -> DriftTree:
        if not 0 <= position < len(self):
            raise IndexError("Position is outside the array.")
        return self.assign_affine(position, position + 1, value)

    def _sum_from(self, summary: Summary) -> Scalar:
        return summary.m * (self.a - self.b) + _s1(summary.m) * self.b + summary.U

    def _squares_from(self, summary: Summary) -> Scalar:
        p, v, m = self.a - self.b, self.b, summary.m
        return (m * p * p + 2 * _s1(m) * p * v + _s2(m) * v * v
                + 2 * p * summary.U + 2 * v * summary.V + summary.W)

    def total(self) -> Scalar:
        """Whole-array sum in O(1); padded affine-tail terms are subtracted."""
        if len(self) == 0:
            return 0
        summary = self.root.summary
        tail = summary.m - len(self)
        last = self.a + (summary.m - 1) * self.b + summary.T
        velocity = self.b + summary.R
        first_tail = last - (tail - 1) * velocity
        return self._sum_from(summary) - (tail * first_tail + velocity * (tail * (tail - 1) // 2))

    def total_squares(self) -> Scalar:
        """Whole-array sum of squares in O(1), with exact padding correction."""
        if len(self) == 0:
            return 0
        summary = self.root.summary
        tail = summary.m - len(self)
        last = self.a + (summary.m - 1) * self.b + summary.T
        velocity = self.b + summary.R
        first = last - (tail - 1) * velocity
        tail_squares = (tail * first * first + 2 * first * velocity * _s1(tail - 1)
                        + velocity * velocity * _s2(tail - 1))
        return self._squares_from(summary) - tail_squares

    def range_sum(self, start: int, end: int) -> Scalar:
        self._range(start, end)
        return (self._sum_from(self.arena._prefix(self.root, end))
                - self._sum_from(self.arena._prefix(self.root, start)))

    def range_squares(self, start: int, end: int) -> Scalar:
        self._range(start, end)
        return (self._squares_from(self.arena._prefix(self.root, end))
                - self._squares_from(self.arena._prefix(self.root, start)))

    def curvature_differences(self, other: DriftTree) -> list[tuple[int, Scalar]]:
        """Return (position, other.q-self.q) at all k semantic disagreements."""
        self.arena._check(other)
        answer: list[tuple[int, Scalar]] = []

        def visit(left: _Node, right: _Node, lo: int, hi: int) -> None:
            self.arena.work.node_visits += 2
            if left is right:
                return
            if hi - lo == 1:
                assert 2 <= lo < len(self)
                answer.append((lo, right.value - left.value))
                return
            mid = (lo + hi) // 2
            visit(left.left, right.left, lo, mid)
            visit(left.right, right.right, mid, hi)

        visit(self.root, other.root, 0, self.arena.capacity)
        return answer

    def affine_diff(self, other: DriftTree) -> list[AffinePiece]:
        """Exact piecewise-affine difference, independent of construction history.

        Cost is O(1+k log(1+n/k)), with k unequal curvature entries and the
        k=0 case interpreted as O(1).  The output has at most k+1 spans.
        """
        self.arena._check(other)
        if not len(self):
            return []
        intercept, slope = other.a - self.a, other.b - self.b
        answer: list[AffinePiece] = []
        start = 0
        for position, delta in self.curvature_differences(other):
            answer.append(AffinePiece(start, position, intercept, slope))
            slope += delta
            intercept += (1 - position) * delta
            start = position
        answer.append(AffinePiece(start, len(self), intercept, slope))
        return answer

    def difference_statistics(self, other: DriftTree) -> DifferenceStatistics:
        count = 0
        signed: Scalar = 0
        absolute: Scalar = 0
        squared: Scalar = 0
        maximum: Scalar = 0
        for piece in self.affine_diff(other):
            signed += _affine_sum(piece, piece.start, piece.end)
            m = piece.end - piece.start
            first = piece.value(piece.start)
            squared += (m * first * first + 2 * first * piece.slope * _s1(m - 1)
                        + piece.slope * piece.slope * _s2(m - 1))
            maximum = max(maximum, abs(first), abs(piece.value(piece.end - 1)))
            for lo, hi, sign in _sign_spans(piece):
                if sign:
                    count += hi - lo
                    absolute += sign * _affine_sum(piece, lo, hi)
        return DifferenceStatistics(count, signed, absolute, squared, maximum)

    def dot(self, other: DriftTree) -> Scalar:
        """Exact inner product from cached squared norms and drift energy.

        This takes O(1+k log(1+n/k)) for k curvature disagreements, including
        O(1) when the arrays differ by one affine trend.  Fraction keeps the
        division by two exact even when both inputs happened to be integers.
        """
        energy = self.difference_statistics(other).squared_sum
        return Fraction(self.total_squares() + other.total_squares() - energy) / 2

    def blend(self, other: DriftTree, fraction: Scalar) -> DriftTree:
        fraction = _scalar(fraction)
        return self.arena.affine_combine([self, other], [1 - fraction, fraction])

    def pointwise_min(self, other: DriftTree) -> DriftTree:
        self.arena._check(other)
        pieces = [(lo, hi, 1 if sign < 0 else 0)
                  for piece in self.affine_diff(other)
                  for lo, hi, sign in _sign_spans(piece)]
        return self.arena.select([self, other], pieces)

    def pointwise_max(self, other: DriftTree) -> DriftTree:
        self.arena._check(other)
        pieces = [(lo, hi, 1 if sign > 0 else 0)
                  for piece in self.affine_diff(other)
                  for lo, hi, sign in _sign_spans(piece)]
        return self.arena.select([self, other], pieces)


def _affine_sum(piece: AffinePiece, lo: int, hi: int) -> Scalar:
    m = hi - lo
    return m * piece.value(lo) + piece.slope * (m * (m - 1) // 2)


def _integer_zero(intercept: Scalar, slope: Scalar) -> int | None:
    if slope == 0:
        return None
    root = -Fraction(intercept) / Fraction(slope)
    return root.numerator if root.denominator == 1 else None


def _sign_spans(piece: AffinePiece) -> list[tuple[int, int, int]]:
    lo, hi = piece.start, piece.end
    if lo == hi:
        return []
    intercept, slope = piece.intercept, piece.slope
    if slope == 0:
        return [(lo, hi, (intercept > 0) - (intercept < 0))]
    orientation = 1 if slope > 0 else -1
    root = -Fraction(intercept) / Fraction(slope)
    floor = root.numerator // root.denominator
    ceil = -((-root.numerator) // root.denominator)
    bounds = [(lo, min(hi, ceil), -orientation),
              (max(lo, ceil), min(hi, floor + 1), 0),
              (max(lo, floor + 1), hi, orientation)]
    return [(a, b, sign) for a, b, sign in bounds if a < b]
