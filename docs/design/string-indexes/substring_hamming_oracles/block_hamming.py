"""Exact block-boundary Hamming oracle with streamed light-match bins.

The heavy block products support literal dot products or packed bitsets.
Neither reference kernel implements asymptotically fast multiplication.
Run this file directly for a small example.
"""

from collections import Counter, defaultdict


class BlockHammingOracle:
    """Index hashable symbols with a positive block width and a heavy-letter budget.

    Queries use the original input order even when the shorter input is second.
    After construction only the two encoded sequences, boundary counts and
    constant-sized metadata remain.
    """

    __slots__ = ("first", "second", "width", "swapped", "boundary")

    def __init__(self, first, second, width, heavy_count, backend="literal"):
        if not isinstance(width, int) or width < 1:
            raise ValueError("width must be a positive integer")
        if not isinstance(heavy_count, int) or heavy_count < 0:
            raise ValueError("heavy_count must be a nonnegative integer")
        if backend not in ("literal", "packed"):
            raise ValueError("backend must be 'literal' or 'packed'")
        self.swapped = len(first) > len(second)
        if self.swapped:
            first, second = second, first
        codes = {}
        self.first = tuple(codes.setdefault(a, len(codes)) for a in first)
        self.second = tuple(codes.setdefault(a, len(codes)) for a in second)
        self.width = min(width, max(1, len(first)))
        n, m = len(first), len(second)
        blocks = n // self.width
        self.boundary = [[0] * (blocks + 1) for _ in range(n + m + 1)]

        heavy = Counter(self.first).most_common(heavy_count)
        slots = {symbol: i for i, (symbol, _) in enumerate(heavy)}
        if slots and blocks:
            if backend == "packed":
                self._count_heavy_packed(slots, blocks)
            else:
                self._count_heavy_literal(slots, blocks)
        self._count_light(slots, blocks)
        for row in self.boundary:
            for b in range(blocks):
                row[b + 1] += row[b]

    def _count_heavy_literal(self, slots, blocks):
        n, m, width = len(self.first), len(self.second), self.width

        def features(sequence, start):
            row = [0] * (width * len(slots))
            for p in range(max(0, start), min(len(sequence), start + width)):
                slot = slots.get(sequence[p])
                if slot is not None:
                    row[(p - start) * len(slots) + slot] = 1
            return row

        left_rows = [features(self.first, b * width) for b in range(blocks)]
        for start in range(1 - width, m):
            column = features(self.second, start)
            for b, row in enumerate(left_rows):
                delta = start - b * width
                self.boundary[delta + n][b + 1] += sum(
                    u * v for u, v in zip(row, column)
                )

    def _count_heavy_packed(self, slots, blocks):
        n, m, width = len(self.first), len(self.second), self.width
        channels = len(slots)
        # Build each left block only once. Bit (t*channels + a) encodes
        # its heavy symbol a at offset t, using the same order as literal.
        rows = []
        for b in range(blocks):
            packed = 0
            for t in range(width):
                slot = slots.get(self.first[b * width + t])
                if slot is not None:
                    packed |= 1 << (t * channels + slot)
            rows.append(packed)

        window = 0
        highest_offset = (width - 1) * channels
        for start in range(1 - width, m):
            # The old leading position drops out. The one entering on the
            # right is implicitly zero after the text ends.
            window >>= channels
            q = start + width - 1
            if q < m:
                slot = slots.get(self.second[q])
                if slot is not None:
                    window |= 1 << (highest_offset + slot)
            for b, row in enumerate(rows):
                delta = start - b * width
                self.boundary[delta + n][b + 1] += (row & window).bit_count()

    def _count_light(self, slots, blocks):
        occurrences = defaultdict(list)
        for q, symbol in enumerate(self.second):
            if symbol not in slots:
                occurrences[symbol].append(q)
        completed = blocks * self.width
        for p in range(completed):
            symbol = self.first[p]
            if symbol not in slots:
                bin_index = p // self.width + 1
                for q in occurrences.get(symbol, ()):
                    self.boundary[q - p + len(self.first)][bin_index] += 1

    def _matches_before(self, end, delta):
        b = end // self.width
        total = self.boundary[delta + len(self.first)][b]
        for p in range(b * self.width, end):
            q = p + delta
            if 0 <= q < len(self.second) and self.first[p] == self.second[q]:
                total += 1
        return total

    def distance(self, first_start, second_start, length):
        """Return the mismatch count for two zero-based, half-open substrings."""
        if self.swapped:
            first_start, second_start = second_start, first_start
        if (min(first_start, second_start, length) < 0
                or first_start + length > len(self.first)
                or second_start + length > len(self.second)):
            raise ValueError("query outside the input strings")
        if length == 0:
            return 0
        delta = second_start - first_start
        return (length - self._matches_before(first_start + length, delta)
                + self._matches_before(first_start, delta))


if __name__ == "__main__":
    for method in ("literal", "packed"):
        index = BlockHammingOracle("GATTACAGAT", "TAGATTACAT", 4, 2, method)
        # Compare CAGAT with TAGAT, crossing a block boundary.
        print(f"{method}: {index.distance(5, 0, 5)} mismatch")
