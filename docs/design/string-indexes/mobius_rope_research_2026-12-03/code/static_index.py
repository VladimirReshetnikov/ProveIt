"""Exact constant-query-time projective LCE on a frozen track collection.

The index really implements its asymptotic query algorithm.  The suffix
array is constructed by deterministic radix doubling.  Kasai's algorithm
builds the ordinary LCP array.  A half-logarithmic blocked RMQ uses one
monotone-stack mask per entry and a sparse table only on block minima;
its total storage is linear, and each RMQ uses a constant number of word
operations and array accesses.

Each slice's projective code differs from its raw, whole-track code only
at the first occurrences of its first at most three distinct point values.
The union of two exception sets has constant size.  In fact a projective
LCE needs at most three raw LCE calls and three exceptional comparisons:
at a first unequal discovery position, NEW differs from a repeat and the
query stops.  Only common discovery positions can be passed.  All answers
are exact, and the number of probes is independent of the slice length.

Arithmetic on field elements is counted separately from their bit size.
No random fingerprints or floating-point operations occur in this module.
"""

from __future__ import annotations

from typing import Iterable, Sequence

from projective import (
    Field, Matrix, Point, QQ, Token, encode, frame_map, identity_matrix,
    normalize_point,
)


NEW: Token = ("N",)


def _initial_ranks(tokens: Sequence[tuple]) -> tuple[list[int], list[int]]:
    """Assign ordered symbol ranks without using a hash table."""
    order = sorted(range(len(tokens)), key=tokens.__getitem__)
    ranks = [0] * len(tokens)
    last = None
    rank = -1
    for i in order:
        if rank < 0 or tokens[i] != last:
            rank += 1
            last = tokens[i]
        ranks[i] = rank
    return ranks, order


def _counting_sort(order: Sequence[int], keys: Sequence[int], cap: int) -> list[int]:
    counts = [0] * cap
    for i in order:
        counts[keys[i]] += 1
    total = 0
    for key, count in enumerate(counts):
        counts[key], total = total, total + count
    result = [0] * len(order)
    for i in order:
        key = keys[i]
        result[counts[key]] = i
        counts[key] += 1
    return result


def suffix_array(tokens: Sequence[tuple]) -> tuple[list[int], list[int], list[int]]:
    """Return (suffix order, inverse order, LCP with preceding suffix).

    Initial symbol sorting takes O(m log(m+2)) comparisons.  Every
    doubling round then uses stable counting sorts and O(m) word work.
    """
    m = len(tokens)
    if m == 0:
        return [], [], []
    symbols, order = _initial_ranks(tokens)
    ranks = symbols[:]
    classes = max(ranks) + 1
    width = 1
    while classes < m:
        first = [r + 1 for r in ranks]
        second = [ranks[i + width] + 1 if i + width < m else 0 for i in range(m)]
        order = _counting_sort(order, second, classes + 1)
        order = _counting_sort(order, first, classes + 1)
        updated = [0] * m
        new_classes = 1
        for j in range(1, m):
            previous, current = order[j - 1], order[j]
            if (first[previous], second[previous]) != (first[current], second[current]):
                new_classes += 1
            updated[current] = new_classes - 1
        ranks = updated
        classes = new_classes
        width *= 2

    inverse = [0] * m
    for rank, start in enumerate(order):
        inverse[start] = rank
    lcp = [0] * m
    common = 0
    for i in range(m):
        rank = inverse[i]
        if rank == 0:
            common = 0
            continue
        j = order[rank - 1]
        while i + common < m and j + common < m and symbols[i + common] == symbols[j + common]:
            common += 1
        lcp[rank] = common
        if common:
            common -= 1
    return order, inverse, lcp


class BlockedRMQ:
    """Deterministic O(1) range minima with O(m) retained words.

    An intra-block mask stores the increasing-value monotone stack of
    that block prefix.  After masking positions before the query start,
    its least set bit names the minimum.  A lookup table of size 2^b,
    b=floor(log2(m)/2), avoids assuming a special bit-scan instruction.

    There are O(m/log(m+2)) blocks.  Their ordinary sparse table therefore
    occupies O(m) words, rather than the O(m log m) of a full-array sparse
    table.  The small cases use b=1.
    """

    def __init__(self, values: Sequence[int]):
        self.values = tuple(values)
        m = len(values)
        self.block_size = max(1, (max(1, m).bit_length() - 1) // 2)
        b = self.block_size
        self.masks = [0] * m
        minima: list[int] = []
        for begin in range(0, m, b):
            stack: list[int] = []
            mask = 0
            end = min(begin + b, m)
            for absolute in range(begin, end):
                local = absolute - begin
                while stack and values[begin + stack[-1]] >= values[absolute]:
                    mask &= ~(1 << stack.pop())
                stack.append(local)
                mask |= 1 << local
                self.masks[absolute] = mask
            minima.append(begin + stack[0])

        self.lsb_index = [0] * (1 << b)
        for mask in range(2, 1 << b):
            self.lsb_index[mask] = 0 if mask & 1 else 1 + self.lsb_index[mask >> 1]
        count = len(minima)
        self.logs = [0] * (count + 1)
        for i in range(2, count + 1):
            self.logs[i] = self.logs[i // 2] + 1
        self.sparse = [minima] if count else []
        span = 2
        while span <= count:
            previous = self.sparse[-1]
            half = span // 2
            row = []
            for start in range(count - span + 1):
                a, z = previous[start], previous[start + half]
                row.append(a if values[a] <= values[z] else z)
            self.sparse.append(row)
            span *= 2
        self.queries = 0

    def _within(self, left: int, right: int) -> int:
        begin = left - left % self.block_size
        local_left = left - begin
        candidates = self.masks[right] & ~((1 << local_left) - 1)
        return begin + self.lsb_index[candidates]

    def argmin(self, left: int, right: int) -> int:
        """Return one minimum's index on an inclusive, nonempty interval."""
        if not (0 <= left <= right < len(self.values)):
            raise IndexError("RMQ interval must be nonempty and within the indexed array")
        self.queries += 1
        b = self.block_size
        lo, hi = left // b, right // b
        if lo == hi:
            return self._within(left, right)
        a = self._within(left, (lo + 1) * b - 1)
        z = self._within(hi * b, right)
        answer = a if self.values[a] <= self.values[z] else z
        if hi > lo + 1:
            count = hi - lo - 1
            power = self.logs[count]
            row = self.sparse[power]
            a, z = row[lo + 1], row[hi - (1 << power)]
            interior = a if self.values[a] <= self.values[z] else z
            if self.values[interior] < self.values[answer]:
                answer = interior
        return answer

    def minimum(self, left: int, right: int) -> int:
        return self.values[self.argmin(left, right)]

    def storage_words(self) -> int:
        """Algorithmic array cells; Python object headers are not counted."""
        return (
            len(self.values)
            + len(self.masks)
            + len(self.lsb_index)
            + len(self.logs)
            + sum(map(len, self.sparse))
        )


def suffix_frontiers(sequence: Sequence[Point]) -> tuple[tuple[int, ...], ...]:
    """First occurrences of the first <=3 distinct values of every suffix.

    The reverse recurrence compares at most three point values per input
    position.  No coordinate sorting or hashing is needed.
    """
    n = len(sequence)
    result: list[tuple[int, ...]] = [()] * (n + 1)
    for i in range(n - 1, -1, -1):
        tail = tuple(j for j in result[i + 1] if sequence[j] != sequence[i])
        result[i] = (i,) + tail[:2]
    return tuple(result)


class StaticProjectiveLCE:
    """A frozen collection of projective-line tracks.

    ``lce(track_a, start_a, track_b, start_b, limit=None)`` returns the
    longest common projective prefix of those suffixes, capped by limit.
    The common projectivity is unknown and chosen by the query.

    Empty tracks, infinite coordinates, repeated values and degenerate
    one/two-distinct-value slices are supported.  A query allocates only
    O(1) temporary records and makes at most three raw LCE calls.
    """

    def __init__(self, sequences: Iterable[Iterable[Point]], field: Field = QQ):
        self.field = field
        self.sequences = tuple(tuple(normalize_point(x, field) for x in seq) for seq in sequences)
        self.offsets: list[int] = []
        self.frontiers = []
        tokens: list[tuple] = []
        for number, sequence in enumerate(self.sequences):
            self.offsets.append(len(tokens))
            self.frontiers.append(suffix_frontiers(sequence))
            tokens.extend(encode(sequence, field))
            tokens.append(("S", number))  # a distinct separator outside the code alphabet
        self.tokens = tuple(tokens)
        self.sa, self.rank, self.lcp = suffix_array(self.tokens)
        self.rmq = BlockedRMQ(self.lcp)
        self.last_raw_calls = 0
        self.last_exception_checks = 0
        self.last_exception_positions = 0
        self.total_queries = 0
        self.max_raw_calls = 0

    def raw_lce(self, first: int, second: int) -> int:
        """Ordinary LCE of two positions in the concatenated code tape."""
        n = len(self.tokens)
        if not (0 <= first < n and 0 <= second < n):
            raise IndexError("raw LCE position outside code tape")
        if first == second:
            return n - first
        lo, hi = sorted((self.rank[first], self.rank[second]))
        return self.rmq.minimum(lo + 1, hi)

    def _finish(self, answer: int) -> int:
        self.max_raw_calls = max(self.max_raw_calls, self.last_raw_calls)
        if self.last_raw_calls > 3 or self.last_exception_checks > 3:
            raise AssertionError("constant frontier bound was violated")
        return answer

    def lce(
        self,
        track_a: int,
        start_a: int,
        track_b: int,
        start_b: int,
        limit: int | None = None,
    ) -> int:
        if not (0 <= track_a < len(self.sequences) and 0 <= track_b < len(self.sequences)):
            raise IndexError("unknown track")
        a, z = self.sequences[track_a], self.sequences[track_b]
        if not (0 <= start_a <= len(a) and 0 <= start_b <= len(z)):
            raise IndexError("slice start outside track")
        if limit is not None and limit < 0:
            raise ValueError("length limit must be nonnegative")
        length = min(len(a) - start_a, len(z) - start_b)
        if limit is not None:
            length = min(length, limit)
        self.last_raw_calls = 0
        self.last_exception_checks = 0
        self.last_exception_positions = 0
        self.total_queries += 1
        if length == 0:
            return self._finish(0)

        exceptions_a = tuple(i - start_a for i in self.frontiers[track_a][start_a] if i < start_a + length)
        exceptions_b = tuple(i - start_b for i in self.frontiers[track_b][start_b] if i < start_b + length)
        candidates = sorted(exceptions_a + exceptions_b)
        stops: list[int] = []
        for i in candidates:
            if not stops or stops[-1] != i:
                stops.append(i)
        self.last_exception_positions = len(stops)
        stops.append(length)
        absolute_a = self.offsets[track_a] + start_a
        absolute_b = self.offsets[track_b] + start_b
        cursor = 0
        for stop in stops:
            if cursor < stop:
                self.last_raw_calls += 1
                matched = min(stop - cursor, self.raw_lce(absolute_a + cursor, absolute_b + cursor))
                if matched < stop - cursor:
                    return self._finish(cursor + matched)
                cursor = stop
            if stop == length:
                return self._finish(length)
            self.last_exception_checks += 1
            left = NEW if stop in exceptions_a else self.tokens[absolute_a + stop]
            right = NEW if stop in exceptions_b else self.tokens[absolute_b + stop]
            if left != right:
                return self._finish(stop)
            cursor = stop + 1
        raise AssertionError("end sentinel was not processed")

    def equivalent(
        self, track_a: int, start_a: int, track_b: int, start_b: int, length: int
    ) -> bool:
        if length < 0:
            raise ValueError("length must be nonnegative")
        if not (0 <= track_a < len(self.sequences) and 0 <= track_b < len(self.sequences)):
            raise IndexError("unknown track")
        if start_a + length > len(self.sequences[track_a]) or start_b + length > len(self.sequences[track_b]):
            raise IndexError("requested slice exceeds track end")
        return self.lce(track_a, start_a, track_b, start_b, length) == length

    def matching_prefix(
        self,
        track_a: int,
        start_a: int,
        track_b: int,
        start_b: int,
        limit: int | None = None,
    ) -> tuple[int, Matrix]:
        """Return the projective LCE and one exact map for that prefix.

        Only the at most three cached discovery coordinates of the matched
        prefix are read after LCE.  An empty prefix returns the identity.
        Thus recovery adds constant field/word work to the frozen query.
        """
        length = self.lce(track_a, start_a, track_b, start_b, limit)
        if length == 0:
            return 0, identity_matrix(self.field)
        events = tuple(p for p in self.frontiers[track_a][start_a] if p < start_a + length)
        source_frame = tuple(self.sequences[track_a][p] for p in events)
        target_frame = tuple(self.sequences[track_b][start_b + p - start_a] for p in events)
        return length, frame_map(source_frame, target_frame, self.field)

    def statistics(self) -> dict[str, int]:
        return {
            "tracks": len(self.sequences),
            "points": sum(map(len, self.sequences)),
            "tape_length": len(self.tokens),
            "rmq_block_size": self.rmq.block_size,
            "rmq_array_cells": self.rmq.storage_words(),
            "queries": self.total_queries,
            "max_raw_lce_calls": self.max_raw_calls,
        }
