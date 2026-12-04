"""AffineMerge: exact persistent arrays with symbolic three-way merging.

Research reference implementation, Python 3.11+, standard library only.
The arithmetic model in the paper counts exact field operations.  This
implementation uses Fraction, so Python execution time also depends on bit size.
All coordinates are zero-based and intervals are half-open.  A merge returns
both a left-completed version and a complete, exact conflict index.
"""

from __future__ import annotations

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from heapq import merge as merge_sorted
from typing import Iterable, Iterator, Optional

Scalar = int | Fraction
ZERO = Fraction(0)
ONE = Fraction(1)


def rational(value: Scalar) -> Fraction:
    """Reject approximate inputs: equality is part of the merge semantics."""
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use int or fractions.Fraction for exact arithmetic")
    return Fraction(value)


class Stats:
    """Optional observable work counters; never used by the algorithms."""

    NAMES = (
        "nodes_created", "joins", "splits", "value_reads", "region_visits",
        "exception_candidates", "occurrence_queries", "anchor_comparisons",
    )

    def __init__(self) -> None:
        self.reset()

    def reset(self) -> None:
        self.counts = dict.fromkeys(self.NAMES, 0)

    def add(self, name: str, amount: int = 1) -> None:
        self.counts[name] += amount

    def snapshot(self) -> dict[str, int]:
        return self.counts.copy()


@dataclass(frozen=True, slots=True)
class Template:
    a: Fraction
    b: Fraction
    keys: tuple[Fraction, ...] = ()
    values: tuple[Fraction, ...] = ()


@dataclass(frozen=True, slots=True)
class Function:
    """scale * (template affine function with overrides) + offset."""

    template: Template
    scale: Fraction = ONE
    offset: Fraction = ZERO

    @staticmethod
    def affine(a: Scalar, b: Scalar) -> Function:
        return Function(Template(rational(a), rational(b)))

    def default(self) -> tuple[Fraction, Fraction]:
        return (self.scale * self.template.a,
                self.scale * self.template.b + self.offset)

    def evaluate(self, x: Scalar) -> Fraction:
        j = bisect_left(self.template.keys, x)
        if j < len(self.template.keys) and self.template.keys[j] == x:
            value = self.template.values[j]
        else:
            value = self.template.a * x + self.template.b
        return self.scale * value + self.offset

    def transformed(self, a: Fraction, b: Fraction) -> Function:
        if a == ONE and b == ZERO:
            return self
        if a == ZERO:
            return Function.affine(ZERO, b)
        return Function(self.template, a * self.scale, a * self.offset + b)


@dataclass(frozen=True, slots=True)
class Node:
    length: int
    height: int
    leaves: int
    left: Optional[Node] = None
    right: Optional[Node] = None
    function: Optional[Function] = None
    tag_a: Fraction = ONE
    tag_b: Fraction = ZERO


def _height(t: Optional[Node]) -> int:
    return 0 if t is None else t.height


def _leaf(length: int, f: Function, stats: Stats) -> Node:
    assert length > 0
    stats.add("nodes_created")
    return Node(length, 1, 1, function=f)


def _branch(left: Node, right: Node, stats: Stats) -> Node:
    stats.add("nodes_created")
    return Node(left.length + right.length, max(left.height, right.height) + 1,
                left.leaves + right.leaves, left, right)


def _apply(t: Optional[Node], a: Fraction, b: Fraction,
           stats: Stats) -> Optional[Node]:
    if t is None or (a == ONE and b == ZERO):
        return t
    if a == ZERO:
        # All values become equal; the entire covered partition can disappear.
        return _leaf(t.length, Function.affine(ZERO, b), stats)
    if t.function is not None:
        return _leaf(t.length, t.function.transformed(a, b), stats)
    stats.add("nodes_created")
    return Node(t.length, t.height, t.leaves, t.left, t.right, None,
                a * t.tag_a, a * t.tag_b + b)


def _children(t: Node, stats: Stats) -> tuple[Node, Node]:
    assert t.left is not None and t.right is not None and t.function is None
    left = _apply(t.left, t.tag_a, t.tag_b, stats)
    right = _apply(t.right, t.tag_a, t.tag_b, stats)
    assert left is not None and right is not None
    return left, right


def _balance(left: Node, right: Node, stats: Stats) -> Node:
    if left.height > right.height + 1:
        ll, lr = _children(left, stats)
        if ll.height >= lr.height:
            return _branch(ll, _branch(lr, right, stats), stats)
        lrl, lrr = _children(lr, stats)
        return _branch(_branch(ll, lrl, stats),
                       _branch(lrr, right, stats), stats)
    if right.height > left.height + 1:
        rl, rr = _children(right, stats)
        if rr.height >= rl.height:
            return _branch(_branch(left, rl, stats), rr, stats)
        rll, rlr = _children(rl, stats)
        return _branch(_branch(left, rll, stats),
                       _branch(rlr, rr, stats), stats)
    return _branch(left, right, stats)


def _join(left: Optional[Node], right: Optional[Node],
          stats: Stats) -> Optional[Node]:
    stats.add("joins")
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        ll, lr = _children(left, stats)
        joined = _join(lr, right, stats)
        assert joined is not None
        return _balance(ll, joined, stats)
    if right.height > left.height + 1:
        rl, rr = _children(right, stats)
        joined = _join(left, rl, stats)
        assert joined is not None
        return _balance(joined, rr, stats)
    return _branch(left, right, stats)


def _split(t: Optional[Node], k: int,
           stats: Stats) -> tuple[Optional[Node], Optional[Node]]:
    stats.add("splits")
    if t is None:
        assert k == 0
        return None, None
    assert 0 <= k <= t.length
    if k == 0:
        return None, t
    if k == t.length:
        return t, None
    if t.function is not None:
        return _leaf(k, t.function, stats), _leaf(t.length - k, t.function, stats)
    left, right = _children(t, stats)
    if k < left.length:
        prefix, suffix = _split(left, k, stats)
        return prefix, _join(suffix, right, stats)
    if k > left.length:
        prefix, suffix = _split(right, k - left.length, stats)
        return _join(left, prefix, stats), suffix
    return left, right


def _build_segments(items: list[tuple[int, Function]], stats: Stats) -> Node:
    assert items

    def rec(lo: int, hi: int) -> Node:
        if hi - lo == 1:
            length, f = items[lo]
            return _leaf(length, f, stats)
        mid = (lo + hi) // 2
        return _branch(rec(lo, mid), rec(mid, hi), stats)

    return rec(0, len(items))


def _iter_segments(root: Node, offset: int = 0) -> Iterator[tuple[int, int, Function]]:
    stack = [(root, offset, ONE, ZERO)]
    while stack:
        t, start, a, b = stack.pop()
        if t.function is not None:
            yield start, start + t.length, t.function.transformed(a, b)
        else:
            a, b = a * t.tag_a, a * t.tag_b + b
            assert t.left is not None and t.right is not None
            stack.append((t.right, start + t.left.length, a, b))
            stack.append((t.left, start, a, b))


@dataclass(frozen=True, slots=True)
class Version:
    arena: Arena
    root: Node

    @property
    def pieces(self) -> int:
        return self.root.leaves

    def branch(self) -> Version:
        return self

    def _interval(self, lo: int, hi: int) -> None:
        if not 0 <= lo <= hi <= self.arena.n:
            raise IndexError("Invalid half-open interval")

    def affine(self, lo: int, hi: int, a: Scalar, b: Scalar) -> Version:
        self._interval(lo, hi)
        a, b = rational(a), rational(b)
        if lo == hi or (a == ONE and b == ZERO):
            return self
        stats = self.arena.stats
        prefix, tail = _split(self.root, lo, stats)
        middle, suffix = _split(tail, hi - lo, stats)
        middle = _apply(middle, a, b, stats)
        root = _join(_join(prefix, middle, stats), suffix, stats)
        assert root is not None
        return Version(self.arena, root)

    def assign(self, index: int, value: Scalar) -> Version:
        return self.affine(index, index + 1, ZERO, value)

    def guarded_affine(self, lo: int, hi: int, sentinel: Scalar,
                       a: Scalar, b: Scalar,
                       replacement: Optional[Scalar] = None) -> Version:
        """If current y==sentinel use replacement, otherwise use a*y+b.

        The default replacement preserves the sentinel.  Complexity depends on
        the affected descriptors and their exception maps, not just tree height.
        """
        self._interval(lo, hi)
        sentinel, a, b = rational(sentinel), rational(a), rational(b)
        replacement = sentinel if replacement is None else rational(replacement)
        if lo == hi or (a == ONE and b == ZERO and replacement == sentinel):
            return self
        stats = self.arena.stats
        prefix, tail = _split(self.root, lo, stats)
        middle, suffix = _split(tail, hi - lo, stats)
        assert middle is not None
        items = []
        for start, end, f in _iter_segments(middle, lo):
            out = self.arena._guard_region(start, end, f, sentinel, a, b, replacement)
            items.append((end - start, out))
        updated = _build_segments(items, stats)
        root = _join(_join(prefix, updated, stats), suffix, stats)
        assert root is not None
        return Version(self.arena, root)

    def copy_range(self, source: Version, lo: int, hi: int) -> Version:
        """Copy source[lo:hi] into exactly the same destination coordinates."""
        self._interval(lo, hi)
        if source.arena is not self.arena:
            raise ValueError("All versions must share the identical anchor arena")
        if lo == hi or source is self:
            return self
        stats = self.arena.stats
        prefix, tail = _split(self.root, lo, stats)
        _, suffix = _split(tail, hi - lo, stats)
        _, source_tail = _split(source.root, lo, stats)
        middle, _ = _split(source_tail, hi - lo, stats)
        root = _join(_join(prefix, middle, stats), suffix, stats)
        assert root is not None
        return Version(self.arena, root)

    def get(self, index: int) -> Fraction:
        if not 0 <= index < self.arena.n:
            raise IndexError("Index out of range")
        self.arena.stats.add("value_reads")
        t, k = self.root, index
        a, b = ONE, ZERO
        while t.function is None:
            a, b = a * t.tag_a, a * t.tag_b + b
            assert t.left is not None and t.right is not None
            if k < t.left.length:
                t = t.left
            else:
                k -= t.left.length
                t = t.right
        return a * t.function.evaluate(self.arena.anchor[index]) + b

    def segments(self) -> Iterator[tuple[int, int, Function]]:
        yield from _iter_segments(self.root)

    def materialize(self) -> list[Fraction]:
        result: list[Fraction] = []
        for start, end, f in self.segments():
            result.extend(f.evaluate(x) for x in self.arena.anchor[start:end])
        return result

    def validate(self) -> None:
        """Structural invariant checker used by independent oracle tests."""
        seen: set[int] = set()

        def rec(t: Node) -> None:
            if id(t) in seen:
                return
            seen.add(id(t))
            if t.function is not None:
                assert t.left is None and t.right is None
                assert t.height == t.leaves == 1 and t.length > 0
                assert t.tag_a == ONE and t.tag_b == ZERO
                e = t.function.template
                assert len(e.keys) == len(e.values)
                assert all(e.keys[j] < e.keys[j + 1] for j in range(len(e.keys) - 1))
                assert all(y != e.a * x + e.b for x, y in zip(e.keys, e.values))
                return
            assert t.left is not None and t.right is not None
            rec(t.left)
            rec(t.right)
            assert abs(t.left.height - t.right.height) <= 1
            assert t.height == max(t.left.height, t.right.height) + 1
            assert t.length == t.left.length + t.right.length
            assert t.leaves == t.left.leaves + t.right.leaves
            assert t.tag_a != ZERO

        rec(self.root)
        assert self.root.length == self.arena.n


@dataclass(frozen=True, slots=True)
class MaskPiece:
    start: int
    end: int
    default: bool
    keys: tuple[Fraction, ...]
    count: int


class ConflictIndex:
    """Immutable mask; keys toggle the default bit on anchor-value classes."""

    def __init__(self, arena: Arena, pieces: Iterable[MaskPiece]) -> None:
        self.arena = arena
        self.pieces = tuple(pieces)
        self.ends = tuple(p.end for p in self.pieces)
        prefix = [0]
        for p in self.pieces:
            prefix.append(prefix[-1] + p.count)
        self.prefix = tuple(prefix)
        self.total = prefix[-1]

    def _local_count(self, piece: MaskPiece, end: int) -> int:
        count = (end - piece.start) if piece.default else 0
        sign = -1 if piece.default else 1
        for x in piece.keys:
            count += sign * self.arena.frequency(x, piece.start, end)
        return count

    def rank(self, end: int) -> int:
        """Number of conflicts at indices strictly below end."""
        if not 0 <= end <= self.arena.n:
            raise IndexError("Prefix endpoint out of range")
        if end == self.arena.n:
            return self.total
        j = bisect_right(self.ends, end)
        return self.prefix[j] + self._local_count(self.pieces[j], end)

    def contains(self, index: int) -> bool:
        if not 0 <= index < self.arena.n:
            raise IndexError("Index out of range")
        p = self.pieces[bisect_right(self.ends, index)]
        x = self.arena.anchor[index]
        j = bisect_left(p.keys, x)
        flip = j < len(p.keys) and p.keys[j] == x
        return p.default != flip

    def select(self, k: int) -> int:
        """Index of the zero-based k-th conflict."""
        if not 0 <= k < self.total:
            raise IndexError("Conflict rank out of range")
        j = bisect_right(self.prefix, k) - 1
        p = self.pieces[j]
        target = k - self.prefix[j]
        if not p.keys:
            assert p.default
            return p.start + target
        lo, hi = p.start, p.end - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if self._local_count(p, mid + 1) > target:
                hi = mid
            else:
                lo = mid + 1
        return lo

    def report(self) -> Iterator[int]:
        for k in range(self.total):
            yield self.select(k)


@dataclass(frozen=True, slots=True)
class MergeResult:
    version: Version
    conflicts: ConflictIndex


class Arena:
    """One immutable coordinate anchor and its static occurrence index."""

    def __init__(self, anchor: Iterable[Scalar]) -> None:
        self.anchor = tuple(rational(x) for x in anchor)
        if not self.anchor:
            raise ValueError("The reference implementation requires n >= 1")
        self.n = len(self.anchor)
        self.stats = Stats()
        sorted_items = sorted((x, i) for i, x in enumerate(self.anchor))
        values: list[Fraction] = []
        lists: list[list[int]] = []
        for x, i in sorted_items:
            if not values or x != values[-1]:
                values.append(x)
                lists.append([])
            lists[-1].append(i)
        self.values = tuple(values)
        self.positions = tuple(tuple(items) for items in lists)
        self.initial = Version(self, _leaf(self.n, Function.affine(ONE, ZERO), self.stats))

    def _lower_bound(self, data: tuple, value) -> int:
        lo, hi = 0, len(data)
        while lo < hi:
            self.stats.add("anchor_comparisons")
            mid = (lo + hi) // 2
            if data[mid] < value:
                lo = mid + 1
            else:
                hi = mid
        return lo

    def frequency(self, value: Fraction, start: int, end: int) -> int:
        self.stats.add("occurrence_queries")
        j = self._lower_bound(self.values, value)
        if j == len(self.values) or self.values[j] != value:
            return 0
        positions = self.positions[j]
        return self._lower_bound(positions, end) - self._lower_bound(positions, start)

    def _guard_region(self, start: int, end: int, f: Function, sentinel: Fraction,
                      a: Fraction, b: Fraction, replacement: Fraction) -> Function:
        self.stats.add("region_visits")
        fa, fb = f.default()
        out_a, out_b = ((ZERO, replacement) if fa == ZERO and fb == sentinel
                        else (a * fa, a * fb + b))
        roots = [(sentinel - fb) / fa] if fa != ZERO else []
        keys, values = [], []
        cursor = 0
        previous = None
        for x in merge_sorted(f.template.keys, roots):
            if previous is not None and x == previous:
                continue
            previous = x
            self.stats.add("exception_candidates")
            if cursor < len(f.template.keys) and f.template.keys[cursor] == x:
                y = f.scale * f.template.values[cursor] + f.offset
                cursor += 1
            else:
                y = fa * x + fb
            value = replacement if y == sentinel else a * y + b
            if value != out_a * x + out_b and self.frequency(x, start, end):
                keys.append(x)
                values.append(value)
        return Function(Template(out_a, out_b, tuple(keys), tuple(values)))

    def _merge_region(self, start: int, end: int, base: Function,
                      left: Function, right: Function) -> tuple[Function, MaskPiece]:
        self.stats.add("region_visits")
        fs = (base, left, right)
        defaults = tuple(f.default() for f in fs)
        ba, bb = defaults[0]
        la, lb = defaults[1]
        ra, rb = defaults[2]
        out_a, out_b = (ra, rb) if (la, lb) == (ba, bb) else (la, lb)
        generic_conflict = (defaults[0] != defaults[1] and
                            defaults[0] != defaults[2] and
                            defaults[1] != defaults[2])
        roots = []
        for j, k in ((0, 1), (0, 2), (1, 2)):
            a, b = defaults[j][0] - defaults[k][0], defaults[j][1] - defaults[k][1]
            if a != ZERO:
                roots.append(-b / a)
        roots.sort()
        candidates = merge_sorted(*(f.template.keys for f in fs), roots)
        cursors = [0, 0, 0]
        output_keys: list[Fraction] = []
        output_values: list[Fraction] = []
        mask_keys: list[Fraction] = []
        count = (end - start) if generic_conflict else 0
        previous = None
        for x in candidates:
            if previous is not None and x == previous:
                continue
            previous = x
            self.stats.add("exception_candidates")
            actual = []
            for j, f in enumerate(fs):
                e = f.template
                q = cursors[j]
                # Every input key belongs to the sorted candidate union.
                if q < len(e.keys) and e.keys[q] == x:
                    actual.append(f.scale * e.values[q] + f.offset)
                    cursors[j] += 1
                else:
                    actual.append(defaults[j][0] * x + defaults[j][1])
            bv, lv, rv = actual
            merged = rv if lv == bv else lv
            conflict = lv != bv and rv != bv and lv != rv
            freq = self.frequency(x, start, end)
            if freq == 0:
                # Keeps every retained key globally valid, and locally active.
                continue
            if merged != out_a * x + out_b:
                output_keys.append(x)
                output_values.append(merged)
            if conflict != generic_conflict:
                mask_keys.append(x)
                count += freq if conflict else -freq
        output = Function(Template(out_a, out_b, tuple(output_keys), tuple(output_values)))
        mask = MaskPiece(start, end, generic_conflict, tuple(mask_keys), count)
        return output, mask

    def merge(self, base: Version, left: Version, right: Version) -> MergeResult:
        """Exact three-way conflicts plus a version choosing left on conflicts.

        The base is supplied explicitly.  It may itself be an earlier merge;
        no ancestry search or operation-intent reconciliation is performed.
        """
        if any(v.arena is not self for v in (base, left, right)):
            raise ValueError("Merge operands must share the identical anchor arena")
        segments = [list(v.segments()) for v in (base, left, right)]
        cursors = [0, 0, 0]
        position = 0
        output: list[tuple[int, Function]] = []
        masks: list[MaskPiece] = []
        while position < self.n:
            current = [segments[j][cursors[j]] for j in range(3)]
            end = min(piece[1] for piece in current)
            f, mask = self._merge_region(position, end, *(piece[2] for piece in current))
            output.append((end - position, f))
            masks.append(mask)
            position = end
            for j in range(3):
                if current[j][1] == end:
                    cursors[j] += 1
        root = _build_segments(output, self.stats)
        return MergeResult(Version(self, root), ConflictIndex(self, masks))


__all__ = ["Arena", "Version", "MergeResult", "ConflictIndex", "Function", "Template"]
