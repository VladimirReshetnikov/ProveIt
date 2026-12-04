"""Run with python3 verify.py, using only the standard library."""
import itertools
import math
import random

from marked_paths import Histograms, PathIndex, terminal_histograms
from products import (
    karatsuba_convolution, schoolbook_convolution, schoolbook_product, tiled_strassen,
)


def brute(n, edges, s, t, marks, r):
    """Independent enumeration. Carries the visited set and path weight."""
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
    width = r + 1
    empty = lambda: {v: [0] * width for v in marks}
    h = Histograms([0] * width, empty(), empty(), empty())

    def record(hist, index, value):
        if index < width:
            hist[index] += value

    def visit(u, seen, w):
        if u in marks:
            seen = seen | {u}
        if u == t:
            k = len(seen)
            record(h.total, k, w)
            for v in marks:
                record(h.suppressed[v], k - int(v in seen), w)
                if v in seen:
                    record(h.through[v], k - 1, w)
                else:
                    record(h.knockout[v], k, w)
            return
        for v, edge in adj[u]:
            visit(v, seen, w * edge)

    visit(s, set(), 1)
    return h


def exhaustive():
    queries = 0
    for n in range(1, 5):
        allowed = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(allowed)):
            edges = [(u, v, 1) for i, (u, v) in enumerate(allowed) if mask >> i & 1]
            index = PathIndex(n, edges)
            for bits in range(1 << n):
                marks = [i for i in range(n) if bits >> i & 1]
                for r in range(len(marks) + 1):
                    s, t = 0, n - 1
                    assert index.query(s, t, marks, r) == brute(n, edges, s, t, marks, r)
                    queries += 1
    return queries


def randomized(rng):
    for _ in range(500):
        n = rng.randrange(1, 10)
        edges = []
        for u in range(n):
            for v in range(u + 1, n):
                for __ in range(rng.choice((0, 0, 1, 1, 2))):
                    edges.append((u, v, rng.randrange(-3, 4)))
        index = PathIndex(n, edges)
        marks = rng.sample(range(n), rng.randrange(n + 1))
        s, t = rng.randrange(n), rng.randrange(n)
        r = rng.randrange(len(marks) + 1)
        assert index.query(s, t, marks, r) == brute(n, edges, s, t, marks, r)
    return 500


def product(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def reduce_graph(a, b):
    """Entry j (zero-based) has j marked tail vertices before the sink."""
    d, ell = len(a), len(b[0])
    rows = list(range(1, d + 1))
    mids = list(range(d + 1, 2*d + 1))
    # tail[0] is the sink; tail[j] -> tail[j-1] points forward.
    tail = list(range(2*d + ell, 2*d, -1))
    edges = [(0, u, 1) for u in rows]
    edges += [(u, v, a[i][h]) for i, u in enumerate(rows) for h, v in enumerate(mids)]
    edges += [(u, v, b[h][j]) for h, u in enumerate(mids) for j, v in enumerate(tail)]
    edges += [(tail[j], tail[j-1], 1) for j in range(1, ell)]
    index = PathIndex(2*d + ell + 1, edges)
    hist = index.query(0, tail[0], rows + tail[1:], ell - 1)
    return [hist.through[u] for u in rows]


def reduce_kernel(a, b):
    """Strict triangular kernel Row->Mid->Tail and tail shift.

    through[i]=(z-1)^2 * sum_j (AB)[i,ell-1-j]*(z-1)^j. Divide the
    unit (z-1)^2 modulo z^ell and undo the Taylor shift.
    """
    d, ell = len(a), len(b[0])
    k = 2*d + ell
    mat = [[0] * k for _ in range(k)]
    for i in range(d):
        mat[i][d:2*d] = a[i]
        mat[d+i][2*d:] = b[i]
    for j in range(ell - 1):
        mat[2*d+j][2*d+j+1] = 1
    hist = terminal_histograms(mat, [1]*d + [0]*(k-d), [0]*(k-1) + [1],
                               0, range(k), ell - 1)
    answer = []
    for i in range(d):
        # Taylor coefficients of 1/(1-z)^2 are j+1.
        quotient = [sum((j+1)*hist.through[i][p-j] for j in range(p+1))
                    for p in range(ell)]
        shifted = [sum(math.comb(j, p)*quotient[j] for j in range(p, ell))
                   for p in range(ell)]
        answer.append(shifted[::-1])
    return answer


def reductions(rng):
    cases = 0
    for d in range(1, 9):
        for ell in range(1, d + 1):
            for _ in range(4):
                a = [[rng.randint(-5, 5) for _ in range(d)] for _ in range(d)]
                b = [[rng.randint(-5, 5) for _ in range(ell)] for _ in range(d)]
                expected = product(a, b)
                assert reduce_graph(a, b) == expected
                assert reduce_kernel(a, b) == expected
                cases += 1
    return cases


def fast_checks(rng):
    matrix_cases = 0
    for rows, inner, cols in itertools.product((1, 2, 3, 5, 9), repeat=3):
        a = [[rng.randint(-5, 5) for _ in range(inner)] for _ in range(rows)]
        b = [[rng.randint(-5, 5) for _ in range(cols)] for _ in range(inner)]
        assert tiled_strassen(a, b, threshold=1) == product(a, b)
        matrix_cases += 1
    poly_cases = 0
    for width in range(1, 34):
        a = [rng.randint(-8, 8) for _ in range(width)]
        b = [rng.randint(-8, 8) for _ in range(width)]
        assert karatsuba_convolution(a, b, threshold=1) == schoolbook_convolution(a, b)
        poly_cases += 1
    query_cases = 0
    for n in (2, 3, 5, 7, 9, 10, 13):
        for _ in range(8):
            edges = [(u, v, rng.randint(-3, 3)) for u in range(n)
                     for v in range(u+1, n) if rng.randrange(2)]
            index = PathIndex(n, edges)
            marks = rng.sample(range(n), rng.randrange(max(1, n//2), n+1))
            for r in sorted({0, 1, len(marks)//2, len(marks)}):
                actual = index.query(0, n-1, marks, r, backend="fast", threshold=1)
                assert actual == index.query(0, n-1, marks, r)
                assert actual == brute(n, edges, 0, n-1, marks, r)
                query_cases += 1
    return matrix_cases, poly_cases, query_cases


class ProductCounter(int):
    """Count leaf multiplications even for zeros, to measure dense schedules."""
    count = 0

    def __bool__(self):
        return True

    def __add__(self, other):
        return ProductCounter(int(self) + int(other))

    __radd__ = __add__

    def __sub__(self, other):
        return ProductCounter(int(self) - int(other))

    def __mul__(self, other):
        ProductCounter.count += 1
        return ProductCounter(int(self) * int(other))


def multiplication_counts():
    for n in (2, 4, 8, 16):
        matrix = [[ProductCounter(i+j+1) for j in range(n)] for i in range(n)]
        ProductCounter.count = 0
        slow = schoolbook_product(matrix, matrix)
        dense = ProductCounter.count
        ProductCounter.count = 0
        fast = tiled_strassen(matrix, matrix, threshold=1)
        assert fast == slow
        assert dense == n**3
        assert ProductCounter.count == 7**(n.bit_length()-1)
        print(f"  n={n:2d}  schoolbook={dense:4d}  Strassen={ProductCounter.count:4d}")


if __name__ == "__main__":
    rng = random.Random(20261203)
    print(f"Exhaustive forward unit-weight DAG queries: {exhaustive()}")
    print(f"Random signed multigraph queries: {randomized(rng)}")
    print(f"Rectangular products recovered by both reductions: {reductions(rng)}")
    matrix, poly, query = fast_checks(rng)
    print(f"Fast backend: {matrix} rectangular products, {poly} convolutions, "
          f"{query} graph queries checked against enumeration and schoolbook")
    print("Observed scalar multiplications for one dense square block (threshold=1):")
    multiplication_counts()
    print("All checks passed.")
