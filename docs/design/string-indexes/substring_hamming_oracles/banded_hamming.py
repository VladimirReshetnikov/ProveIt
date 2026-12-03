"""Exact Hamming queries on two strings with a bounded starting offset."""

from hamming_oracle import SubstringHammingOracle


class BandedHammingOracle:
    """Lengths may span any number of chunks. The offset must satisfy |j-i| <= width."""

    def __init__(self, first, second, width, macro, stride, heavy_count=None,
                 coarse_method="scan"):
        self.n = len(first)
        if len(second) != self.n:
            raise ValueError("the two input strings must have equal lengths")
        if not isinstance(width, int) or not 1 <= width <= self.n:
            raise ValueError("width must lie between 1 and the string length")
        self.width = width

        # A private negative code pads T. User symbols, including negative
        # integers or None, receive nonnegative codes shared by both strings.
        codes = {}
        first = tuple(codes.setdefault(s, len(codes)) for s in first)
        second = tuple(codes.setdefault(s, len(codes)) for s in second)
        self.panels = []
        self.boundary = [[0] * (2 * width + 1)]
        for start in range(0, self.n, width):
            end = min(start + width, self.n)
            # Global position start-width maps to local index 0. For any
            # allowed delta, first[start] aligns with panel_t[width+delta].
            lo, hi = start - width, end + width
            panel_t = ((-1,) * max(0, -lo) + second[max(0, lo):min(hi, self.n)]
                       + (-1,) * max(0, hi - self.n))
            panel = SubstringHammingOracle(first[start:end], panel_t, macro, stride,
                                           heavy_count, coarse_method)
            self.panels.append(panel)
            size = end - start
            self.boundary.append([
                count + size - panel.distance(0, column, size)
                for column, count in enumerate(self.boundary[-1])
            ])

    def _matches_before(self, position, column):
        if position == self.n:
            return self.boundary[-1][column]
        chunk, tail = divmod(position, self.width)
        count = self.boundary[chunk][column]
        if tail:
            count += tail - self.panels[chunk].distance(0, column, tail)
        return count

    def distance(self, first_start, second_start, length):
        """Return the mismatch count on two zero-based half-open substrings."""
        if (min(first_start, second_start, length) < 0
                or max(first_start, second_start) + length > self.n):
            raise ValueError("query outside the input strings")
        delta = second_start - first_start
        if abs(delta) > self.width:
            raise ValueError("the starting offset is outside the indexed band")
        if length == 0:
            return 0
        column = self.width + delta
        matched = (self._matches_before(first_start + length, column)
                   - self._matches_before(first_start, column))
        return length - matched
