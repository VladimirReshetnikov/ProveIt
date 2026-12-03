"""Exact Hamming distances between equal-length substrings of two static sequences.

The selected-entry backend uses plain integer dot products. The macro prefix
table can use explicit diagonal scans or a literal dense matrix product.
Neither reference kernel implements the accelerated matrix algorithms used
in the paper's complexity bounds.
Coordinates and substring endpoints are zero-based. Symbols must be hashable.
"""

from bisect import bisect_left
from collections import Counter, defaultdict


class DirectEntryBackend:
    """Evaluate selected entries from explicit 0/1 feature rows."""

    def __init__(self, left_rows, right_rows):
        self.left_rows = left_rows
        self.right_rows = right_rows
        self.calls = 0

    def entry(self, left_id, right_id):
        self.calls += 1
        left = self.left_rows[left_id]
        right = self.right_rows[right_id]
        return sum(u * v for u, v in zip(left, right))


class SubstringHammingOracle:
    """Static oracle on independent input sequences; repeated substrings may overlap.

    heavy_count selects up to that many most frequent distinct symbols in the
    first sequence. Ties use the order of first occurrence. None selects all.
    macro is a positive multiple of stride. A single instance can serve every
    equal-length aligned query on any valid pair of starting positions.
    """

    def __init__(self, first, second, macro, stride, heavy_count=None, coarse_method="scan"):
        if not isinstance(macro, int) or not isinstance(stride, int):
            raise ValueError("macro and stride must be integers")
        if macro < 1 or stride < 1 or macro % stride:
            raise ValueError("macro must be a positive multiple of stride")
        if heavy_count is not None and (
            not isinstance(heavy_count, int) or heavy_count < 0
        ):
            raise ValueError("heavy_count must be a nonnegative integer or None")
        if coarse_method not in ("scan", "product"):
            raise ValueError("coarse_method must be 'scan' or 'product'")

        self.first = tuple(first)
        self.second = tuple(second)
        self.n, self.m = len(self.first), len(self.second)
        self.macro, self.stride = macro, stride

        heavy = Counter(self.first).most_common(heavy_count)
        self.slot = {symbol: k for k, (symbol, _) in enumerate(heavy)}
        self.light_positions, self.light_offsets = self._build_light_rank()
        if coarse_method == "scan":
            self.coarse = self._build_coarse_by_scan()
        else:
            self.coarse = self._build_coarse_by_product()

        left = []
        for end in range(0, self.n + 1, stride):
            macro_start = end // macro * macro
            left.append(self._indicator_row(self.first, macro_start, end))
        right = [
            self._indicator_row(self.second, max(0, end - macro), end)
            for end in range(self.m + 1)
        ]
        self.backend = DirectEntryBackend(left, right)

    def _indicator_row(self, sequence, start, end):
        """Coordinate (offset, symbol) uses the distance backward from end."""
        width = len(self.slot)
        row = [0] * (self.macro * width)
        for position in range(start, end):
            symbol_slot = self.slot.get(sequence[position])
            if symbol_slot is not None:
                offset = end - 1 - position
                row[offset * width + symbol_slot] = 1
        return tuple(row)

    def _build_light_rank(self):
        positions = defaultdict(list)
        for j, symbol in enumerate(self.second):
            if symbol not in self.slot:
                positions[symbol].append(j)
        blocks = (self.n + self.macro - 1) // self.macro
        by_diagonal = [[] for _ in range(self.n + self.m + 1)]
        offsets = [[0] * (blocks + 1) for _ in by_diagonal]
        for i, symbol in enumerate(self.first):
            if symbol not in self.slot:
                for j in positions.get(symbol, ()):
                    diagonal = j - i + self.n
                    by_diagonal[diagonal].append(i)
                    offsets[diagonal][i // self.macro + 1] += 1
        # Enumeration in increasing i already sorts each block. Prefix counts
        # become half-open slices into that diagonal's packed position list.
        for row in offsets:
            for block in range(blocks):
                row[block + 1] += row[block]
        return by_diagonal, offsets

    def _light_prefix(self, x, delta):
        block, remainder = divmod(x, self.macro)
        diagonal = delta + self.n
        offsets = self.light_offsets[diagonal]
        if remainder == 0:
            return offsets[block]
        positions = self.light_positions[diagonal]
        return bisect_left(positions, x, offsets[block], offsets[block + 1])

    def _build_coarse_by_scan(self):
        """coarse[delta+n][q] counts heavy matches at first positions < q*macro."""
        table = []
        for delta in range(-self.n, self.m + 1):
            counts = [0]
            total = 0
            for i in range(self.n // self.macro * self.macro):
                j = i + delta
                if (
                    0 <= j < self.m
                    and self.first[i] in self.slot
                    and self.first[i] == self.second[j]
                ):
                    total += 1
                if (i + 1) % self.macro == 0:
                    counts.append(total)
            table.append(counts)
        return table

    def _forward_row(self, sequence, start):
        width = len(self.slot)
        row = [0] * (self.macro * width)
        for position in range(max(0, start), min(len(sequence), start + self.macro)):
            symbol_slot = self.slot.get(sequence[position])
            if symbol_slot is not None:
                row[(position - start) * width + symbol_slot] = 1
        return row

    def _build_coarse_by_product(self):
        """Multiply explicit macro rows by all overlapping zero-extended T windows."""
        full_blocks = self.n // self.macro
        first_window = 1 - self.macro
        left = [self._forward_row(self.first, q * self.macro) for q in range(full_blocks)]
        right_columns = [
            self._forward_row(self.second, start)
            for start in range(first_window, self.m)
        ]
        product = [
            [sum(u * v for u, v in zip(row, column)) for column in right_columns]
            for row in left
        ]
        table = []
        for delta in range(-self.n, self.m + 1):
            prefix = [0]
            for q in range(full_blocks):
                start = q * self.macro + delta
                contribution = 0
                if first_window <= start < self.m:
                    contribution = product[q][start - first_window]
                prefix.append(prefix[-1] + contribution)
            table.append(prefix)
        return table

    def _heavy_prefix(self, x, delta):
        if not self.slot:
            return 0
        macro_no, excess = divmod(x, self.macro)
        start = macro_no * self.macro
        end = start + excess // self.stride * self.stride
        total = self.coarse[delta + self.n][macro_no]
        other_end = end + delta
        if end > start and other_end > 0:
            total += self.backend.entry(end // self.stride, other_end)
        for i in range(end, x):
            j = i + delta
            if (
                0 <= j < self.m
                and self.first[i] in self.slot
                and self.first[i] == self.second[j]
            ):
                total += 1
        return total

    def distance(self, first_start, second_start, length):
        """Return the number of mismatches. A zero-length query may start at an end."""
        if (
            first_start < 0
            or second_start < 0
            or length < 0
            or first_start + length > self.n
            or second_start + length > self.m
        ):
            raise ValueError("query outside the two input sequences")
        if length == 0:
            return 0
        delta = second_start - first_start
        end = first_start + length
        light_matches = self._light_prefix(end, delta) - self._light_prefix(
            first_start, delta
        )
        heavy_matches = self._heavy_prefix(end, delta) - self._heavy_prefix(
            first_start, delta
        )
        return length - light_matches - heavy_matches

    def select_mismatch(self, first_start, second_start, length, rank):
        """Offset of the one-based rank-th mismatch, or None if it is absent."""
        if not isinstance(rank, int) or rank <= 0:
            raise ValueError("rank must be a positive integer")
        if self.distance(first_start, second_start, length) < rank:
            return None
        low, high = 1, length
        while low < high:
            mid = (low + high) // 2
            if self.distance(first_start, second_start, mid) >= rank:
                high = mid
            else:
                low = mid + 1
        return low - 1
