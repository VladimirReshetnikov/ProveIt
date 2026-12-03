"""Pooled orthogonal range counts for substring timeline records.

Each input record is (position, lo, hi, label, prev).  Its length interval
is inclusive.  Labels are hashable, and prev is the previous occurrence
position valid over that interval, or -1.  Text windows are zero-based and
right-exclusive.  The optional inverse suffix array filters the first side
by suffix rank, after its window has selected representatives.

The materialized backend stores all heavy-row products and scans the shorter
row otherwise, with binary-search lookups. It implements the elementary
index without an assumed matrix-product kernel. The default thin-reference
backend tabulates rare-column contributions and evaluates frequent-column
dots by an ordinary dense loop at query time. The theoretical AF selected-
entry oracle and its faster query bound are not implemented here.

Construction uses Python dictionaries to aggregate canonical box rows. Box
lookup after construction is a binary search in a sorted array.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import product
from math import isqrt


class _Axis:
    """Complete binary tree on the distinct coordinates of one axis."""

    def __init__(self, values):
        self.values = sorted(set(values))
        self.base = 1 << (max(1, len(self.values)) - 1).bit_length()
        self.ancestors = {}
        for rank, value in enumerate(self.values):
            node = self.base + rank
            chain = []
            while node:
                chain.append(node)
                node //= 2
            self.ancestors[value] = tuple(chain)

    def cover(self, begin, end):
        """Disjoint canonical nodes for the half-open interval of ranks."""
        if begin >= end:
            return ()
        if begin == 0 and end == len(self.values):
            return (1,)
        left, right = self.base + begin, self.base + end
        nodes = []
        while left < right:
            if left % 2:
                nodes.append(left)
                left += 1
            if right % 2:
                right -= 1
                nodes.append(right)
            left //= 2
            right //= 2
        return nodes


class _SparseGram:
    """Exact row products; ordinary arithmetic backend for the dense core."""

    def __init__(self, rows, row_cutoff, column_cutoff):
        self.rows = rows
        self.heavy = {i for i, row in enumerate(rows) if len(row) > row_cutoff}
        degree = Counter()
        for row in rows:
            degree.update(row.keys())
        frequent = {label for label, count in degree.items() if count > column_cutoff}
        frequent_index = {label: i for i, label in enumerate(frequent)}
        self.dense = {}
        self.has_frequent = set()
        rare_postings = defaultdict(list)
        # Coalesce equal heavy rows only after measuring the original degrees.
        # This avoids a large table of identical rare-column pair answers on
        # tiny examples with many redundant canonical boxes.
        signature_ids = {}
        self.heavy_class = {}
        for row_id in sorted(self.heavy):
            signature = tuple(sorted(rows[row_id].items()))
            i = signature_ids.setdefault(signature, len(signature_ids))
            self.heavy_class[row_id] = i
            if i in self.dense:
                continue
            dense = [0] * len(frequent)
            for label, weight in signature:
                if label in frequent:
                    dense[frequent_index[label]] = weight
                    self.has_frequent.add(i)
                else:
                    rare_postings[label].append((i, weight))
            self.dense[i] = dense

        self.rare = defaultdict(int)
        for posting in rare_postings.values():
            for stop, (j, weight_j) in enumerate(posting):
                for index in range(stop + 1):
                    i, weight_i = posting[index]
                    self.rare[i, j] += weight_i * weight_j

        self.stats = {
            "rows": len(rows),
            "nonzeros": sum(map(len, rows)),
            "labels": len(degree),
            "heavy_rows": len(self.heavy),
            "frequent_labels": len(frequent),
            "heavy_row_classes": len(self.dense),
            "rare_pairs_stored": len(self.rare),
            "light_row_queries": 0,
            "heavy_pair_queries": 0,
            "rare_nonzero_queries": 0,
            "dense_core_queries": 0,
        }

    def dot(self, i, j):
        if i not in self.heavy or j not in self.heavy:
            self.stats["light_row_queries"] += 1
            a, b = self.rows[i], self.rows[j]
            if len(a) > len(b):
                a, b = b, a
            return sum(weight * b.get(label, 0) for label, weight in a.items())

        self.stats["heavy_pair_queries"] += 1
        i, j = self.heavy_class[i], self.heavy_class[j]
        value = self.rare.get((min(i, j), max(i, j)), 0)
        if value:
            self.stats["rare_nonzero_queries"] += 1
        if i in self.has_frequent and j in self.has_frequent:
            self.stats["dense_core_queries"] += 1
            value += sum(x * y for x, y in zip(self.dense[i], self.dense[j]))
        return value


class _MaterializedGram:
    """Store heavy Gram entries and binary-search the longer row on light probes."""

    def __init__(self, rows, row_cutoff):
        self.rows = []
        self.heavy_index = []
        heavy_rows = []
        nonzeros = sum(map(len, rows))
        if row_cutoff is None:
            row_cutoff = isqrt(max(1, nonzeros) - 1) + 1
        for i, row in enumerate(rows):
            keys = sorted(row)
            self.rows.append((keys, [row[key] for key in keys]))
            if len(keys) > row_cutoff:
                self.heavy_index.append(len(heavy_rows))
                heavy_rows.append(i)
            else:
                self.heavy_index.append(-1)

        self.table = [
            [self._scan(i, heavy_rows[k]) for k in range(limit + 1)]
            for limit, i in enumerate(heavy_rows)
        ]
        self.stats = {
            "rows": len(rows),
            "nonzeros": nonzeros,
            "row_cutoff": row_cutoff,
            "heavy_rows": len(heavy_rows),
            "materialized_entries": sum(map(len, self.table)),
            "light_row_queries": 0,
            "heavy_pair_queries": 0,
        }

    def _scan(self, i, j):
        a, wa = self.rows[i]
        b, wb = self.rows[j]
        if len(a) > len(b):
            a, wa, b, wb = b, wb, a, wa
        value = 0
        for label, weight in zip(a, wa):
            k = bisect_left(b, label)
            if k < len(b) and b[k] == label:
                value += weight * wb[k]
        return value

    def dot(self, i, j):
        x, y = self.heavy_index[i], self.heavy_index[j]
        if x < 0 or y < 0:
            self.stats["light_row_queries"] += 1
            return self._scan(i, j)
        self.stats["heavy_pair_queries"] += 1
        return self.table[max(x, y)][min(x, y)]


class RangeIndex:
    """Pool canonical boxes and count equal labels selected by two windows.

    row_cutoff and column_cutoff are inclusive light-degree limits measured
    in nonzero entries across all pooled rows.  stats exposes construction
    sizes and cumulative execution counters.  The optional suffix_ranks is
    indexed by text position, as an inverse suffix array. Use backend="materialized"
    for the elementary table. Its default row cutoff is ceil(sqrt(max(1,M))),
    where M is the number of nonzeros across all canonical rows.
    """

    def __init__(self, records, row_cutoff=None, column_cutoff=16, suffix_ranks=None,
                 backend="thin-reference"):
        if backend not in ("thin-reference", "materialized"):
            raise ValueError("backend must be 'thin-reference' or 'materialized'")
        if (row_cutoff is not None and row_cutoff < 0) or column_cutoff < 0:
            raise ValueError("degree cutoffs must be nonnegative")
        points = []
        labels = {}
        for position, lo, hi, label, prev in records:
            if not (0 <= position and 1 <= lo <= hi and -1 <= prev < position):
                raise ValueError("invalid timeline record")
            key = (position, lo, hi, prev)
            if suffix_ranks is not None:
                key += (suffix_ranks[position],)
            points.append((key, labels.setdefault(label, len(labels))))

        self.has_rank = suffix_ranks is not None
        self.axes = [
            _Axis(coord[i] for coord, _ in points) for i in range(4 + self.has_rank)
        ]
        pooled = {}
        rows = []
        for coordinates, label_id in points:
            ancestors = [axis.ancestors[val] for axis, val in zip(self.axes, coordinates)]
            for box in product(*ancestors):
                index = pooled.get(box)
                if index is None:
                    index = len(rows)
                    pooled[box] = index
                    rows.append({})
                row = rows[index]
                row[label_id] = row.get(label_id, 0) + 1
        self.box_keys = sorted(pooled)
        self.box_rows = [pooled[box] for box in self.box_keys]
        if backend == "materialized":
            self.gram = _MaterializedGram(rows, row_cutoff)
        else:
            cutoff = 16 if row_cutoff is None else row_cutoff
            self.gram = _SparseGram(rows, cutoff, column_cutoff)
            self.gram.stats["row_cutoff"] = cutoff
        self.stats = self.gram.stats
        self.stats["backend"] = backend
        self.stats["records"] = len(points)

    def _selected_rows(self, window, length, origin, rank_end):
        begin, end = window
        if begin >= end:
            return []
        pos, lo, hi, prev = self.axes[:4]
        covers = [
            pos.cover(bisect_left(pos.values, begin), bisect_left(pos.values, end)),
            lo.cover(0, bisect_right(lo.values, length)),
            hi.cover(bisect_left(hi.values, length), len(hi.values)),
            (1,) if origin is None else prev.cover(0, bisect_left(prev.values, origin)),
        ]
        if self.has_rank:
            rank = self.axes[4]
            covers.append(
                (1,) if rank_end is None else rank.cover(0, bisect_left(rank.values, rank_end))
            )
        found = []
        for box in product(*covers):
            i = bisect_left(self.box_keys, box)
            if i < len(self.box_keys) and self.box_keys[i] == box:
                found.append(self.box_rows[i])
        return found

    def count_starts(self, first, second, length, distinct=False, *,
                     first_origin=None, second_origin=None, first_rank_end=None):
        """Count on half-open *start* ranges, with optional original origins.

        Leaving an origin unset uses its start range's left boundary for the
        prev test.  Supply the original text window's left boundary when a
        representative search narrows a start range.
        """
        if length <= 0:
            raise ValueError("substring length must be positive")
        if first_rank_end is not None and not self.has_rank:
            raise ValueError("rank filtering requires suffix_ranks at construction")
        a = (first[0] if first_origin is None else first_origin) if distinct else None
        c = (second[0] if second_origin is None else second_origin) if distinct else None
        left = self._selected_rows(first, length, a, first_rank_end)
        right = self._selected_rows(second, length, c, None)
        return sum(self.gram.dot(i, j) for i in left for j in right)

    def count(self, first, second, length, distinct=False, first_rank_end=None):
        """Count equal length-k occurrence pairs or distinct shared labels.

        A text window [a,b) permits starts in [a,b-k+1).  Distinct mode
        selects prev < a separately in each window.  If first_rank_end=h
        is supplied, the selected occurrence on the first side must have
        suffix rank < h.
        """
        a, b = first
        c, d = second
        return self.count_starts(
            (a, b - length + 1), (c, d - length + 1), length, distinct,
            first_rank_end=first_rank_end,
        )
