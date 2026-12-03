"""Exact dot products from repeated projected feature rows.

ProjectionTables(index, groups, max_cells) splits the actual feature columns
of a TreeProductIndex into contiguous, nearly equal groups. For each group,
store a rectangular dot-product table for its distinct red and blue signatures.
At query time the two row IDs select one scalar from each table. A sorted
residual list per red row provides the final correction by binary search.
If the actual width is zero, no groups or tables are needed.

max_cells is a required finite budget on the total number of table entries.
The constructor counts signatures and checks this budget before allocating
any dot-product table. The row-ID arrays, signatures and residual lists have
separate memory costs. The Python builder interns signatures using dictionaries.
Queries use arrays, arithmetic and binary search, taking O(g + log(2+n)) integer
operations for g groups and n blue rows. Python integer costs depend on bit size.

Run this file directly to execute the example and differential checks.
"""

from bisect import bisect_left


def _encode_rows(rows, width, groups):
    """Return the signature IDs by group and the dictionaries they index."""
    ids = [[] for _ in range(groups)]
    dictionaries = [{} for _ in range(groups)]
    signatures = [[] for _ in range(groups)]
    for row in rows:
        parts = [[] for _ in range(groups)]
        for column, value in sorted(row.items()):
            # Group b covers floor(b*width/groups)..floor((b+1)*width/groups)-1.
            if value:
                group = ((column + 1) * groups - 1) // width
                parts[group].append((column, value))
        for group, part in enumerate(parts):
            signature = tuple(part)
            identifier = dictionaries[group].get(signature)
            if identifier is None:
                identifier = len(signatures[group])
                dictionaries[group][signature] = identifier
                signatures[group].append(signature)
            ids[group].append(identifier)
    return ids, signatures


class ProjectionTables:
    """Precompute exact inner products subject to a total cell budget."""

    def __init__(self, index, groups, max_cells):
        if not isinstance(groups, int) or groups < 0:
            raise ValueError("groups must be a nonnegative integer")
        if not isinstance(max_cells, int) or max_cells < 0:
            raise ValueError("max_cells must be a nonnegative integer")
        width = index.width
        if width and not 1 <= groups <= width:
            raise ValueError("groups must lie between 1 and the number of feature columns")
        self.groups = groups if width else 0
        self.nleft, self.nright = len(index.left_features), len(index.right_features)
        self.left_ids, reds = _encode_rows(index.left_features, width, self.groups)
        self.right_ids, blues = _encode_rows(index.right_features, width, self.groups)
        counts = [len(a) * len(b) for a, b in zip(reds, blues)]
        cells = sum(counts)
        if cells > max_cells:
            raise ValueError(f"dot tables require {cells} cells, above the budget of {max_cells}")

        self.tables = []
        for left, right in zip(reds, blues):
            # Signature IDs are stable array offsets after construction.
            right_maps = [dict(signature) for signature in right]
            table = [[sum(v * mapping.get(k, 0) for k, v in signature)
                      for mapping in right_maps] for signature in left]
            self.tables.append(table)

        self.residuals = [[] for _ in range(self.nleft)]
        for (i, j), value in index.residual_entries():
            self.residuals[i].append((j, value))
        for row in self.residuals:
            row.sort()
        self.stats = dict(
            groups=self.groups,
            red_signatures=[len(group) for group in reds],
            blue_signatures=[len(group) for group in blues],
            table_cells=cells,
            nonzero_corrections=sum(map(len, self.residuals)),
        )

    def query(self, i, j):
        if not (0 <= i < self.nleft and 0 <= j < self.nright):
            raise IndexError("catalog row index out of range")
        value = 0
        for g, table in enumerate(self.tables):
            value += table[self.left_ids[g][i]][self.right_ids[g][j]]
        row = self.residuals[i]
        pos = bisect_left(row, (j,))
        if pos != len(row) and row[pos][0] == j:
            value += row[pos][1]
        return value


def _demo():
    import json
    from tree_index import TreeProductIndex

    # Each group of eight factors uses a different pair of bits to determine
    # the leaf weight. Every row still visits its own distinct leaf in a factor.
    n, d, g = 128, 64, 8

    def leaf(i, k, side):
        shift = (k // 8 + side) % 7
        rotated = ((i >> shift) | (i << (7 - shift))) & 127
        return 1 + ((rotated + k * (1 + 2 * side)) % n)

    star = [(0, v, 1 + (v - 1) % 4) for v in range(1, n + 1)]
    left = [tuple(leaf(i, k, 0) for k in range(d)) for i in range(n)]
    right = [tuple(leaf(i, k, 1) for k in range(d)) for i in range(n)]
    index = TreeProductIndex([star] * d, left, right, leaf_limit=2)
    tables = ProjectionTables(index, g, max_cells=128)
    assert index.stats["heavy_clusters"] == d
    assert tables.stats["table_cells"] == 128
    assert len({tuple(sorted(row.items())) for row in index.left_features}) == n
    assert len({tuple(sorted(row.items())) for row in index.right_features}) == n
    for i in range(n):
        for j in range(n):
            assert tables.query(i, j) == index.direct(i, j)

    try:
        ProjectionTables(index, g, max_cells=127)
    except ValueError as error:
        assert "128 cells" in str(error)
    else:
        raise AssertionError("table budget was exceeded")

    # Cover uneven group boundaries, powered factors, and a zero-width index.
    path = [(0, 1, 0), (1, 2, 5), (2, 3, 2)]
    small = [(0,), (1,), (2,), (3,), (1,)]
    extra = 0
    for limit in (2, 20):
        for power in (1, 2, 3):
            sample = TreeProductIndex([path], small, small[::-1], limit, power)
            for count in {0 if sample.width == 0 else 1, min(3, sample.width), sample.width}:
                probe = ProjectionTables(sample, count, max_cells=4096)
                for i in range(len(small)):
                    for j in range(len(small)):
                        assert probe.query(i, j) == sample.direct(i, j)
                        extra += 1
    print(json.dumps(dict(
        dimensions=d, distinct_red_records=n, distinct_blue_records=n,
        distinct_whole_red_signatures=n, distinct_whole_blue_signatures=n,
        **tables.stats, star_pair_checks=n*n, additional_pair_checks=extra,
        rejected_cell_budget=127,
    ), indent=2, sort_keys=True))


if __name__ == "__main__":
    _demo()
