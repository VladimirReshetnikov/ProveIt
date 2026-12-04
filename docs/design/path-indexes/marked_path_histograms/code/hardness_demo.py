"""Recover a rectangular integer matrix product from marked-path histograms.

Run with "python hardness_demo.py" next to marked_paths.py.  Kernel construction
uses only the two input matrices and line sums.  Direct products and a graph
traversal appear only in the independent tests.
"""

from itertools import accumulate
import random

from marked_paths import terminal_histograms


def dimensions(a, b, limit):
    """Check nonempty m by r and r by c nonnegative integer matrices."""
    m, r = len(a), len(b)
    if not m or not r or not b[0]:
        raise ValueError("all dimensions must be positive")
    c = len(b[0])
    if any(len(row) != r for row in a) or any(len(row) != c for row in b):
        raise ValueError("incompatible matrix dimensions")
    if any(not isinstance(x, int) or x < 0 for row in a for x in row):
        raise ValueError("left entries must be nonnegative integers")
    if any(not isinstance(x, int) or not 0 <= x <= limit for row in b for x in row):
        raise ValueError("right entries must be integers in [0, limit]")
    return m, r, c


def transfer_input(a, b, limit=1):
    """Build the complete marked-to-marked transfer kernel and both boundaries.

    The marks are the rows, one middle from each twin pair, and all tails
    except the last (the unmarked sink). Unassigned kernel cells, including
    the diagonal, are zero. The O(k^2) loops never use product entries.
    """
    m, r, c = dimensions(a, b, limit)
    k = m + r + c - 1
    first_tail = m + r
    row_sums = [sum(row) for row in a]
    total_rows = sum(row_sums)
    col_sums = [sum(row[j] for row in a) for j in range(r)]
    kernel = [[0] * k for _ in range(k)]
    start = [1] * m + col_sums + [h * limit * total_rows for h in range(1, c)]
    row_to_sink = [c * limit * row_sum for row_sum in row_sums]
    end = row_to_sink + [sum(row) for row in b] + [1] * (c - 1)
    for i in range(m):
        kernel[i][m:first_tail] = a[i]
        kernel[i][first_tail:] = [h * limit * row_sums[i] for h in range(1, c)]
    for j in range(r):
        kernel[m + j][first_tail:] = list(accumulate(b[j][:-1]))
    for h in range(c - 1):
        kernel[first_tail + h][first_tail + h + 1:] = [1] * (c - h - 2)
    return kernel, start, end, c * limit * total_rows, list(range(k))


def recover(a, b, limit, q, profile="suppressed"):
    """Use bins 0..q-1 to decode the LAST q product columns, in original order.

    'through' counts marks other than the distinguished row.  'suppressed'
    gets the same result using only the full histogram and the individual
    unmarking histograms.  For graph knockouts the row itself contributes one
    more factor of z, so that decoder requests one additional bin.
    """
    m, _, c = dimensions(a, b, limit)
    if not 1 <= q <= c:
        raise ValueError("choose between one and the number of columns")
    if profile not in ("through", "suppressed", "knockout"):
        raise ValueError("unknown profile")
    last_bin = q if profile == "knockout" else q - 1
    hist = terminal_histograms(*transfer_input(a, b, limit), max_hits=last_bin)
    decoded = []
    for i in range(m):
        if profile == "through":
            through = hist.through[i]
        elif profile == "suppressed":
            # F - F_suppressed = (z-1)T, where T excludes the row mark.
            through = list(accumulate(x - y for x, y in zip(hist.suppressed[i], hist.total)))
        else:
            # F - F_knockout = zT.
            through = [hist.total[h] - hist.knockout[i][h] for h in range(1, q + 1)]
        baseline = limit * sum(a[i])
        reversed_columns = list(accumulate(baseline - through[h] for h in range(q)))
        decoded.append(reversed_columns[::-1])
    return decoded


def check_kernel_against_graph(a, b, limit):
    """Independently traverse the graph, including the unmarked twins."""
    m, r, c = dimensions(a, b, limit)
    source = 0
    rows = list(range(1, m + 1))
    mids = list(range(m + 1, m + r + 1))
    twins = list(range(m + r + 1, m + 2 * r + 1))
    tails = list(range(m + 2 * r + 1, m + 2 * r + c + 1))
    sink = tails[-1]
    out = [[] for _ in range(sink + 1)]
    out[source] = [(u, 1) for u in rows]
    for i, u in enumerate(rows):
        for j in range(r):
            out[u].extend([(mids[j], a[i][j]), (twins[j], a[i][j])])
    for j in range(r):
        for h, v in enumerate(tails):
            out[mids[j]].append((v, b[j][h]))
            out[twins[j]].append((v, limit - b[j][h]))
    for u, v in zip(tails, tails[1:]):
        out[u].append((v, 1))

    def paths(start):
        counts = [0] * len(out)
        counts[start] = 1
        for u in range(start, len(out)):
            for v, weight in out[u]:
                counts[v] += counts[u] * weight
        return counts

    kernel, start, end, total, _ = transfer_input(a, b, limit)
    marks = rows + mids + tails[:-1]
    from_source = paths(source)
    assert total == from_source[sink]
    assert start == [from_source[v] for v in marks]
    for i, u in enumerate(marks):
        counts = paths(u)
        assert end[i] == counts[sink]
        assert kernel[i] == [counts[v] if u < v else 0 for v in marks]


def main():
    rng = random.Random(12032026)
    cases = 0
    decodings = 0
    for m, r, c in [(1, 1, 1), (3, 2, 1), (5, 5, 2), (4, 4, 4), (2, 3, 6)]:
        for limit in (0, 1, 3, 16):
            for _ in range(5):
                a = [[rng.randrange(2 if limit == 1 else 6) for _ in range(r)] for _ in range(m)]
                b = [[rng.randrange(limit + 1) for _ in range(c)] for _ in range(r)]
                check_kernel_against_graph(a, b, limit)
                expected = [[sum(a[i][j] * b[j][h] for j in range(r))
                             for h in range(c)] for i in range(m)]
                for q in range(1, c + 1):
                    for profile in ("through", "suppressed", "knockout"):
                        assert recover(a, b, limit, q, profile) == [row[-q:] for row in expected]
                        decodings += 1
                cases += 1
    print(f"Passed {cases} complete transfer-kernel checks and {decodings} product decodings.")


if __name__ == "__main__":
    main()
