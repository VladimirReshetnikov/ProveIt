"""Exact analytics on a history-relative permutation bridge.

The input runs occur in B order.  At B position j, the represented value is
the position of that record in A.  Signed displacement is therefore
``position_in_A - position_in_B``.  No routine in this module expands runs
into individual records, and no floating-point arithmetic is used.

``PairIndex`` builds in O(r log(r+2)) time and O(r) space for r runs.  Its
scalar metrics are then available as attributes; rank translation and the
signed/absolute displacement CDF and quantile queries take O(log(r+2)).
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from operator import index as integer_index
from typing import Iterable, Sequence

from .core import Run


def _integer(value: int, name: str) -> int:
    """Accept integer-like values without silently truncating a float."""
    try:
        return integer_index(value)
    except TypeError as error:
        raise TypeError(f"{name} must be an integer") from error


def validate_runs(runs: Iterable[Run], n: int) -> tuple[Run, ...]:
    """Validate a permutation bridge without expanding its runs.

    Value intervals must be disjoint and cover [0,n); their order is free.
    Return a tuple so generators can safely be passed to public routines.
    Invalid integer values raise ValueError; noninteger fields raise
    TypeError.  The validation uses O(r log(r+2)) time and O(r) space.
    """
    n = _integer(n, "n")
    if n < 0:
        raise ValueError("n must be nonnegative")
    result = tuple(runs)
    spans: list[tuple[int, int]] = []
    total = 0
    for run in result:
        start = _integer(run.start, "run.start")
        length = _integer(run.length, "run.length")
        step = _integer(run.step, "run.step")
        if length <= 0:
            raise ValueError("run lengths must be positive")
        if step not in (-1, 1):
            raise ValueError("run steps must be +1 or -1")
        finish = start + step * (length - 1)
        lo, hi = min(start, finish), max(start, finish) + 1
        spans.append((lo, hi))
        total += length
    if total != n:
        raise ValueError("run lengths must sum to n")
    boundary = 0
    for lo, hi in sorted(spans):
        if lo != boundary:
            raise ValueError("run value intervals must partition [0,n)")
        boundary = hi
    if boundary != n:
        raise ValueError("run value intervals must partition [0,n)")
    return result


def _append_run(output: list[Run], run: Run) -> None:
    """Append while coalescing adjacent runs having the same step."""
    if output:
        previous = output[-1]
        if (
            previous.step == run.step
            and previous.start + previous.step * previous.length == run.start
        ):
            output[-1] = Run(
                previous.start, previous.length + run.length, previous.step
            )
            return
    output.append(run)


def invert_runs(runs: Iterable[Run], n: int) -> tuple[Run, ...]:
    """Invert a B-to-A bridge, returning its A-to-B bridge.

    At most r runs are returned.  Time O(r log(r+2)); space O(r).
    """
    source = validate_runs(runs, n)
    parts: list[tuple[int, Run]] = []
    position = 0
    for run in source:
        inverse_start = (
            position if run.step == 1 else position + run.length - 1
        )
        parts.append((run.low, Run(inverse_start, run.length, run.step)))
        position += run.length
    output: list[Run] = []
    for _, inverse_run in sorted(parts, key=lambda part: part[0]):
        _append_run(output, inverse_run)
    return tuple(output)


def compose_runs(
    ab_runs: Iterable[Run], bc_runs: Iterable[Run], n: int
) -> tuple[Run, ...]:
    """Compose f_AB: B->A with f_BC: C->B, obtaining f_AC: C->A.

    The image intervals of BC partition B.  Their common refinement with
    AB's domain intervals has at most r+s-1 pieces (zero for n=0).
    Hence this routine does not perform a quadratic cross product.  Its
    time is O((r+s) log(r+s+2)), including validation, and space O(r+s).
    """
    ab = validate_runs(ab_runs, n)
    bc = validate_runs(bc_runs, n)
    if not ab:
        return ()
    starts: list[int] = []
    position = 0
    for run in ab:
        starts.append(position)
        position += run.length
    output: list[Run] = []
    for outer in bc:
        middle = outer.start
        run_index = bisect_right(starts, middle) - 1
        remaining = outer.length
        while remaining:
            inner = ab[run_index]
            inner_start = starts[run_index]
            if outer.step == 1:
                take = min(
                    remaining, inner_start + inner.length - middle
                )
            else:
                take = min(remaining, middle - inner_start + 1)
            first = inner.start + inner.step * (middle - inner_start)
            _append_run(
                output, Run(first, take, inner.step * outer.step)
            )
            remaining -= take
            middle += outer.step * take
            run_index += outer.step
    return tuple(output)


@dataclass(frozen=True, slots=True)
class _HistogramSegment:
    start: int
    stop: int
    even: int
    odd: int

    def mass(self, length: int) -> int:
        """Mass of the first length integer sites of this segment."""
        return (length // 2) * (self.even + self.odd) + (
            (length % 2) * (self.odd if self.start % 2 else self.even)
        )


class DisplacementIndex:
    """An exact integer multiset described by same-parity intervals.

    Each input triple (lo,hi,weight) contributes ``weight`` occurrences
    at lo,lo+2,...,hi, endpoints inclusive.  Endpoints must have the same
    parity and weight must be a nonnegative integer.  A point mass is
    represented by lo==hi.  Empty input is supported.

    The event sweep uses O(q log(q+2)) construction time and O(q) space
    for q input intervals, even if endpoints or total mass are enormous.
    Events are sorted and grouped linearly, rather than accumulated in a
    hash table; adversarial integer endpoints therefore do not weaken the
    deterministic worst-case comparison bound.
    ``kth`` uses zero-based multiset rank.  ``count_leq`` is an inclusive
    cumulative count.  Both queries take O(log(q+2)) time.
    """

    def __init__(self, ranges: Iterable[tuple[int, int, int]]) -> None:
        events: list[tuple[int, int, int]] = []
        for low, high, weight in ranges:
            low = _integer(low, "low")
            high = _integer(high, "high")
            weight = _integer(weight, "weight")
            if low > high or (high - low) % 2:
                raise ValueError("interval endpoints must be ordered and same-parity")
            if weight < 0:
                raise ValueError("interval weights must be nonnegative")
            if not weight:
                continue
            parity = low % 2
            events.append((low, parity, weight))
            events.append((high + 2, parity, -weight))

        events.sort(key=lambda event: event[0])
        grouped: list[tuple[int, int, int]] = []
        for coordinate, parity, delta in events:
            even_delta = delta if parity == 0 else 0
            odd_delta = delta if parity == 1 else 0
            if grouped and grouped[-1][0] == coordinate:
                previous = grouped[-1]
                grouped[-1] = (
                    coordinate, previous[1] + even_delta, previous[2] + odd_delta
                )
            else:
                grouped.append((coordinate, even_delta, odd_delta))
        active = [0, 0]
        segments: list[_HistogramSegment] = []
        cumulative: list[int] = []
        total = 0
        for i, (coordinate, even_delta, odd_delta) in enumerate(grouped):
            active[0] += even_delta
            active[1] += odd_delta
            if i + 1 == len(grouped):
                continue
            following = grouped[i + 1][0]
            segment = _HistogramSegment(
                coordinate, following, active[0], active[1]
            )
            mass = segment.mass(following - coordinate)
            if mass:
                segments.append(segment)
                total += mass
                cumulative.append(total)
        self._segments = tuple(segments)
        self._starts = tuple(segment.start for segment in segments)
        self._cumulative = tuple(cumulative)
        self.total = total

    @property
    def segments(self) -> tuple[tuple[int, int, int, int], ...]:
        """Compressed bins (start,stop,even_height,odd_height), stop exclusive."""
        return tuple(
            (segment.start, segment.stop, segment.even, segment.odd)
            for segment in self._segments
        )

    def count_leq(self, threshold: int) -> int:
        """Return the number of multiset occurrences <= threshold."""
        threshold = _integer(threshold, "threshold")
        i = bisect_right(self._starts, threshold) - 1
        if i < 0:
            return 0
        segment = self._segments[i]
        length = min(threshold + 1, segment.stop) - segment.start
        before = self._cumulative[i - 1] if i else 0
        return before + segment.mass(length)

    def kth(self, rank: int) -> int:
        """Return the displacement at zero-based rank, including multiplicity."""
        rank = _integer(rank, "rank")
        if not 0 <= rank < self.total:
            raise IndexError("multiset rank out of range")
        i = bisect_right(self._cumulative, rank)
        segment = self._segments[i]
        before = self._cumulative[i - 1] if i else 0
        pair_weight = segment.even + segment.odd
        pairs, remainder = divmod(rank - before, pair_weight)
        first_weight = segment.odd if segment.start % 2 else segment.even
        return segment.start + 2 * pairs + (remainder >= first_weight)


def _displacement_ranges(
    runs: Sequence[Run], absolute: bool
) -> list[tuple[int, int, int]]:
    ranges: list[tuple[int, int, int]] = []
    position = 0
    for run in runs:
        difference = run.start - position
        if run.step == 1:
            point = abs(difference) if absolute else difference
            ranges.append((point, point, run.length))
        else:
            low = difference - 2 * (run.length - 1)
            high = difference
            if not absolute:
                ranges.append((low, high, 1))
            else:
                parity = low % 2
                positive_low = max(low, parity)
                if positive_low <= high:
                    ranges.append((positive_low, high, 1))
                negative_high = min(high, -1 if parity else -2)
                if low <= negative_high:
                    ranges.append((-negative_high, -low, 1))
        position += run.length
    return ranges


def _prefix_maximum_ranges(runs: Sequence[Run]) -> list[tuple[int, int, int]]:
    """Represent max(A_position,B_position) by O(r) parity intervals."""
    ranges: list[tuple[int, int, int]] = []

    def add_interval(low: int, high: int) -> None:
        if low > high:
            return
        for parity in (0, 1):
            first = low + (parity - low) % 2
            last = high - (high - parity) % 2
            if first <= last:
                ranges.append((first, last, 1))

    position = 0
    for run in runs:
        if run.step == 1:
            first = max(run.start, position)
            add_interval(first, first + run.length - 1)
        else:
            left_size = min(run.length, max(0, (run.start - position) // 2 + 1))
            add_interval(run.start - left_size + 1, run.start)
            add_interval(position + left_size, position + run.length - 1)
        position += run.length
    return ranges


def _better(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    """Choose maximum length, breaking nonempty ties by earlier run."""
    if left[0] != right[0]:
        return left if left[0] > right[0] else right
    if left[1] < 0:
        return right
    if right[1] < 0:
        return left
    return left if left[1] <= right[1] else right


class PairIndex:
    """Exact comparison and reusable rank/displacement index for two versions.

    ``lcs_witness`` consists of B-position intervals [start,stop).  Their
    concatenation is one maximum common subsequence, represented without
    expanding long forward runs.  A chosen reverse run supplies one item.
    ``ulam_distance`` is n minus LCS, the minimum number of single-item
    remove-and-reinsert moves; it is not a minimum block-edit distance.
    """

    def __init__(self, runs: Iterable[Run], n: int) -> None:
        self.runs = validate_runs(runs, n)
        self.n = _integer(n, "n")
        count = len(self.runs)
        starts: list[int] = []
        position = 0
        for run in self.runs:
            starts.append(position)
            position += run.length
        self._b_starts = tuple(starts)
        by_value = sorted(range(count), key=lambda i: self.runs[i].low)
        self._a_starts = tuple(self.runs[i].low for i in by_value)
        self._a_run_indices = tuple(by_value)
        interval_rank = [0] * count
        for rank, run_index in enumerate(by_value):
            interval_rank[run_index] = rank

        sum_tree = [0] * (count + 1)
        max_tree = [(0, -1)] * (count + 1)
        predecessors = [-1] * count
        best = (0, -1)
        seen = 0
        kendall = 0
        footrule = 0
        squared = 0
        fixed = 0
        maximum = 0

        for i, run in enumerate(self.runs):
            rank = interval_rank[i]
            smaller = 0
            prefix_best = (0, -1)
            node = rank
            while node:
                smaller += sum_tree[node]
                prefix_best = _better(prefix_best, max_tree[node])
                node -= node & -node
            kendall += run.length * (seen - smaller)
            if run.step == -1:
                kendall += run.length * (run.length - 1) // 2
            seen += run.length

            weight = run.length if run.step == 1 else 1
            ending = (prefix_best[0] + weight, i)
            predecessors[i] = prefix_best[1]
            best = _better(best, ending)
            node = rank + 1
            while node <= count:
                sum_tree[node] += run.length
                max_tree[node] = _better(max_tree[node], ending)
                node += node & -node

            length = run.length
            d = run.start - starts[i]
            e = run.step - 1
            first_moment = length * (length - 1) // 2
            second_moment = length * (length - 1) * (2 * length - 1) // 6
            squared += length * d * d + 2 * d * e * first_moment
            squared += e * e * second_moment
            maximum = max(maximum, abs(d), abs(d + e * (length - 1)))
            if run.step == 1:
                footrule += length * abs(d)
                if d == 0:
                    fixed += length
            else:
                nonnegative = min(length, max(0, d // 2 + 1))
                positive_sum = (
                    nonnegative * d - nonnegative * (nonnegative - 1)
                )
                total_sum = length * d - length * (length - 1)
                footrule += 2 * positive_sum - total_sum
                if d % 2 == 0 and 0 <= d // 2 < length:
                    fixed += 1

        witness: list[tuple[int, int]] = []
        current = best[1]
        while current >= 0:
            run = self.runs[current]
            take = run.length if run.step == 1 else 1
            witness.append((starts[current], starts[current] + take))
            current = predecessors[current]
        witness.reverse()
        self.kendall = kendall
        self.lcs_length = best[0]
        self.lcs_witness = tuple(witness)
        self.ulam_distance = self.n - self.lcs_length
        self.footrule = footrule
        self.squared_displacement = squared
        self.hamming = self.n - fixed
        self.max_abs_displacement = maximum
        self.signed_displacements = DisplacementIndex(
            _displacement_ranges(self.runs, absolute=False)
        )
        self.absolute_displacements = DisplacementIndex(
            _displacement_ranges(self.runs, absolute=True)
        )
        self.prefix_maxima = DisplacementIndex(_prefix_maximum_ranges(self.runs))

    def metrics(self) -> dict[str, int]:
        """Return the seven exact scalar comparison statistics."""
        return {
            "kendall": self.kendall,
            "lcs_length": self.lcs_length,
            "ulam_distance": self.ulam_distance,
            "footrule": self.footrule,
            "squared_displacement": self.squared_displacement,
            "hamming": self.hamming,
            "max_abs_displacement": self.max_abs_displacement,
        }

    def map_b_to_a(self, position: int) -> int:
        """Translate a position in B to the same record's position in A."""
        position = _integer(position, "position")
        if not 0 <= position < self.n:
            raise IndexError("position out of range")
        i = bisect_right(self._b_starts, position) - 1
        run = self.runs[i]
        return run.start + run.step * (position - self._b_starts[i])

    def map_a_to_b(self, position: int) -> int:
        """Translate a position in A to the same record's position in B."""
        position = _integer(position, "position")
        if not 0 <= position < self.n:
            raise IndexError("position out of range")
        rank = bisect_right(self._a_starts, position) - 1
        i = self._a_run_indices[rank]
        run = self.runs[i]
        return self._b_starts[i] + (position - run.start) * run.step

    def window_overlap(
        self, a_left: int, a_right: int, b_left: int, b_right: int
    ) -> int:
        """Count shared IDs in the two position windows, in O(r) time."""
        a_left = _integer(a_left, "a_left")
        a_right = _integer(a_right, "a_right")
        b_left = _integer(b_left, "b_left")
        b_right = _integer(b_right, "b_right")
        if not (0 <= a_left <= a_right <= self.n):
            raise ValueError("invalid A window")
        if not (0 <= b_left <= b_right <= self.n):
            raise ValueError("invalid B window")
        answer = 0
        for i, run in enumerate(self.runs):
            left = max(b_left, self._b_starts[i])
            right = min(b_right, self._b_starts[i] + run.length)
            if left >= right:
                continue
            first = run.start + run.step * (left - self._b_starts[i])
            last = first + run.step * (right - left - 1)
            lo, hi = min(first, last), max(first, last) + 1
            answer += max(0, min(hi, a_right) - max(lo, a_left))
        return answer

    def prefix_overlap(self, a_stop: int, b_stop: int | None = None) -> int:
        """Count IDs shared by two prefixes; equal cuts take O(log(r+2)).

        Unequal prefix lengths use the general O(r) window-overlap routine.
        Omitting b_stop selects the same prefix length in both versions.
        """
        if b_stop is None:
            b_stop = a_stop
        a_stop = _integer(a_stop, "a_stop")
        b_stop = _integer(b_stop, "b_stop")
        if not (0 <= a_stop <= self.n and 0 <= b_stop <= self.n):
            raise ValueError("invalid prefix length")
        if a_stop == b_stop:
            return self.prefix_maxima.count_leq(a_stop - 1)
        return self.window_overlap(0, a_stop, 0, b_stop)

    def topk_replacements(self, count: int) -> int:
        """Number entering (and leaving) the top count, in O(log(r+2))."""
        count = _integer(count, "count")
        return count - self.prefix_overlap(count)
