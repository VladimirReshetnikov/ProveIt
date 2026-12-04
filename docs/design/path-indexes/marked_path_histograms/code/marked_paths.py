"""Exact marked-visit histograms for weighted DAG paths.

Vertices are numbered in topological order. Arithmetic is over the integers.
All coefficient arrays use increasing powers of z, including the degree-zero
coefficient. The default backend uses schoolbook loops. Set backend="fast"
to use tiled Strassen multiplication and Karatsuba convolution.
"""

from dataclasses import dataclass
from functools import partial

from products import (
    karatsuba_convolution, schoolbook_convolution, schoolbook_product, tiled_strassen,
)


@dataclass
class Histograms:
    total: list
    # For a path through i, count the marks other than i.
    through: dict
    # All paths remain, but i is unmarked.
    suppressed: dict
    # Remove all paths that visit i.
    knockout: dict


def _upper_solve(kernel, constants, width, multiply):
    """Solve Y = constants + (z-1) K Y modulo z^width."""
    rhs = [[value] + [0] * (width - 1) for value in constants]

    def solve(lo, hi):
        if hi - lo < 2:
            return
        mid = (lo + hi) // 2
        solve(mid, hi)
        # Numeric off-diagonal block times a matrix of coefficient rows.
        block = [row[mid:hi] for row in kernel[lo:mid]]
        correction = multiply(block, rhs[mid:hi])
        for i, product in enumerate(correction, lo):
            for degree, coeff in enumerate(product):
                previous = product[degree - 1] if degree else 0
                rhs[i][degree] += previous - coeff
        solve(lo, mid)

    solve(0, len(constants))
    return rhs


def terminal_histograms(kernel, a, b, path_total, labels, max_hits, *,
                        backend="schoolbook", threshold=32):
    """Compute profiles from a strictly upper-triangular path-sum kernel.

    a_i, b_i are inclusive endpoint-to-mark and mark-to-endpoint path sums.
    labels uniquely name the kernel rows in topological order.
    """
    k = len(labels)
    if max_hits < 0 or max_hits > k:
        raise ValueError("max_hits must be between 0 and the number of marks")
    if len(set(labels)) != k or len(a) != k or len(b) != k or len(kernel) != k:
        raise ValueError("kernel, boundary vectors and distinct labels must agree")
    if any(len(row) != k or any(row[:i + 1]) for i, row in enumerate(kernel)):
        raise ValueError("kernel must be square and strictly upper triangular")
    if threshold < 1:
        raise ValueError("threshold must be positive")
    if backend == "schoolbook":
        multiply, convolve = schoolbook_product, schoolbook_convolution
    elif backend == "fast":
        multiply = partial(tiled_strassen, threshold=threshold)
        convolve = partial(karatsuba_convolution, threshold=threshold)
    else:
        raise ValueError("backend must be 'schoolbook' or 'fast'")
    width = max_hits + 1
    right = _upper_solve(kernel, b, width, multiply)
    reversed_transpose = [
        [kernel[k - 1 - j][k - 1 - i] for j in range(k)] for i in range(k)
    ]
    left = _upper_solve(reversed_transpose, a[::-1], width, multiply)[::-1]
    sums = [sum(x * row[d] for x, row in zip(a, right)) for d in range(width)]
    total = [(sums[d - 1] if d else path_total) - sums[d] for d in range(width)]
    answer = Histograms(total, {}, {}, {})
    for label, prefix, suffix in zip(labels, left, right):
        through = convolve(prefix, suffix)
        knockout = [f - (through[d - 1] if d else 0) for d, f in enumerate(total)]
        answer.through[label] = through
        answer.knockout[label] = knockout
        answer.suppressed[label] = [v + h for v, h in zip(knockout, through)]
    return answer


class PathIndex:
    """Static all-pairs path sums. Supports parallel edges and signed weights."""

    def __init__(self, n, edges):
        if n < 0:
            raise ValueError("negative vertex count")
        outgoing = [[] for _ in range(n)]
        for u, v, weight in edges:
            if not 0 <= u < v < n:
                raise ValueError("edges must point forward in topological order")
            outgoing[u].append((v, weight))
        self.n = n
        self.sums = []
        for s in range(n):
            row = [0] * n
            row[s] = 1  # empty path
            for u in range(s, n):
                for v, weight in outgoing[u]:
                    row[v] += row[u] * weight
            self.sums.append(row)

    def query(self, s, t, marks, max_hits=None, *, backend="schoolbook", threshold=32):
        """Return bins 0..max_hits; by default return the entire histogram."""
        marks = sorted(marks)
        if not (0 <= s < self.n and 0 <= t < self.n):
            raise ValueError("endpoint out of range")
        if any(v < 0 or v >= self.n for v in marks):
            raise ValueError("mark out of range")
        if len(set(marks)) != len(marks):
            raise ValueError("duplicate mark")
        if max_hits is None:
            max_hits = len(marks)
        kernel = [[self.sums[u][v] if u < v else 0 for v in marks] for u in marks]
        a = [self.sums[s][u] for u in marks]
        b = [self.sums[v][t] for v in marks]
        return terminal_histograms(kernel, a, b, self.sums[s][t], marks, max_hits,
                                   backend=backend, threshold=threshold)
