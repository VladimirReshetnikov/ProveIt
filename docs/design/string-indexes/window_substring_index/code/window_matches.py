"""Exact variable-length substring comparisons on two windows of one text.

Windows are zero-based half-open intervals. The materialized backend implements
the elementary heavy-row index. The default thin-reference backend uses a
dense loop in place of the paper's theoretical thin matrix-product oracle.
"""
from range_index import RangeIndex
from timeline import build_timeline, suffix_array


class WindowMatches:
    def __init__(self, text, row_cutoff=None, column_cutoff=12, backend="thin-reference"):
        if backend == "thin-reference" and row_cutoff is None:
            row_cutoff = 4
        self.text = text
        self.sa = suffix_array(text)
        ranks = [0] * len(text)
        for rank, position in enumerate(self.sa):
            ranks[position] = rank
        self.index = RangeIndex(build_timeline(text), row_cutoff=row_cutoff,
                                column_cutoff=column_cutoff, suffix_ranks=ranks, backend=backend)

    def _validate(self, first, second):
        for left, right in (first, second):
            if not 0 <= left <= right <= len(self.text):
                raise ValueError("Window endpoints must satisfy 0 <= left <= right <= n")

    def count(self, first, second, length, distinct=False):
        """Count ordered equal-factor pairs, or distinct shared factors."""
        self._validate(first, second)
        if length <= 0:
            raise ValueError("Factor length must be positive")
        return self.index.count(first, second, length, distinct=distinct)

    def select_word(self, first, second, length, rank):
        """Return (start, length) in first for the rank-th distinct common word.

        Ranks start at one in lexicographic order. Return None for missing ranks.
        No substring needs to be copied.
        """
        total = self.count(first, second, length, distinct=True)
        if not 1 <= rank <= total:
            return None
        low, high = 1, len(self.sa)
        while low < high:
            middle = (low + high) // 2
            hits = self.index.count(first, second, length, distinct=True,
                                    first_rank_end=middle)
            if hits >= rank:
                high = middle
            else:
                low = middle + 1
        return self.sa[low - 1], length

    def extension_quantile(self, first, second, rank):
        """Return the rank-th largest window-clipped LCE, counting zero lengths.

        Returns None if rank is outside the ordered start-pair domain.
        """
        self._validate(first, second)
        size_first = first[1] - first[0]
        size_second = second[1] - second[0]
        if not 1 <= rank <= size_first * size_second:
            return None
        low, high = 0, min(size_first, size_second)
        while low < high:
            middle = (low + high + 1) // 2
            if self.index.count(first, second, middle) >= rank:
                low = middle
            else:
                high = middle - 1
        return low

    def longest_common(self, first, second):
        """Return (length, start_in_first, start_in_second); empty gives (0,None,None)."""
        length = self.extension_quantile(first, second, 1)
        if not length:
            return 0, None, None

        # The lexicographically first common word identifies an occurrence in
        # the first window. Find its earliest mate by growing a prefix of the second.
        p, _ = self.select_word(first, second, length, 1)
        left, right = second[0] + length, second[1]
        while left < right:
            middle = (left + right) // 2
            if self.index.count((p, p + length), (second[0], middle), length):
                right = middle
            else:
                left = middle + 1
        return length, p, left - length
