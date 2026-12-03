"""Executable Strassen queries for graphs with an exact potential cover.

Given an existing GeodesicExposure index, the constructor verifies the cover
and assigns each reachable endpoint pair to one potential that is tight there.
Rational and modular arithmetic use the same addition/multiplication routines.
"""

from fractions import Fraction
from math import inf

from oracle import GeodesicExposure


class _MatrixOps:
    """Small square-matrix routines. Sizes are powers of two."""

    def __init__(self, reduce, cutoff):
        self.reduce = reduce
        self.cutoff = cutoff
        self.strassen_nodes = 0

    def add(self, a, b, sign=1):
        return [[self.reduce(x + sign * y) for x, y in zip(ra, rb)]
                for ra, rb in zip(a, b)]

    @staticmethod
    def split(a):
        h = len(a) // 2
        return ([row[:h] for row in a[:h]], [row[h:] for row in a[:h]],
                [row[:h] for row in a[h:]], [row[h:] for row in a[h:]])

    @staticmethod
    def combine(a, b, c, d):
        return [left + right for left, right in zip(a, b)] + [
            left + right for left, right in zip(c, d)]

    def multiply(self, a, b):
        """Square multiplication by Strassen, with a configurable base case."""
        if len(a) <= self.cutoff:
            columns = list(zip(*b))
            return [[self.reduce(sum(x * y for x, y in zip(row, col)))
                     for col in columns] for row in a]

        self.strassen_nodes += 1
        a11, a12, a21, a22 = self.split(a)
        b11, b12, b21, b22 = self.split(b)
        add, mul = self.add, self.multiply
        p1 = mul(add(a11, a22), add(b11, b22))
        p2 = mul(add(a21, a22), b11)
        p3 = mul(a11, add(b12, b22, -1))
        p4 = mul(a22, add(b21, b11, -1))
        p5 = mul(add(a11, a12), b22)
        p6 = mul(add(a21, a11, -1), add(b11, b12))
        p7 = mul(add(a12, a22, -1), add(b21, b22))
        c11 = add(add(add(p1, p4), p5, -1), p7)
        c22 = add(add(add(p1, p2, -1), p3), p6)
        return self.combine(c11, add(p3, p5), add(p2, p4), c22)

    def boolean_multiply(self, a, b):
        """Boolean product using exact 0/1 integer inputs, including internally."""
        return [[int(value > 0) for value in row] for row in self.multiply(a, b)]

    def closure(self, x, *, boolean=False):
        """Compute (I-X)^(-1) for strictly upper triangular X, without division."""
        if len(x) == 1:
            return [[1]]
        left, cross, _, right = self.split(x)
        a = self.closure(left, boolean=boolean)
        b = self.closure(right, boolean=boolean)
        mul = self.boolean_multiply if boolean else self.multiply
        off = mul(mul(a, cross), b)
        half = len(a)
        return self.combine(a, off, [[0] * half for _ in range(half)], b)


class GradedExposure:
    """Fast geodesic exposure queries with a verified exact potential cover.

    Each potential is an n-entry sequence of integers or Fractions. Coordinate
    differences cannot exceed arc lengths; every reachable pair must be tight
    in at least one coordinate. The underlying fixed-demand oracle is reused.

    For p potentials, validation costs O(p(n^2+m)) time and O(n^2+pn) space.
    A query with k marks, including its gradient, uses O(p k^log2(7)) ring
    and index operations for fixed cutoff. Query space is O(k^2). The count
    last_strassen_nodes records actual non-base multiplication calls.
    """

    _repairs_uncovered = False

    def __init__(self, oracle, potentials, *, cutoff=16):
        self._set_charts(oracle, potentials, cutoff)
        n = oracle.n
        for index, phi in enumerate(self.potentials):
            for u in range(n):
                for v, d in enumerate(oracle.distance[u]):
                    if self.owner[u][v] < 0 and d != inf and phi[v] - phi[u] == d:
                        self.owner[u][v] = index
        if not self._repairs_uncovered:
            for u in range(n):
                for v, d in enumerate(oracle.distance[u]):
                    if d != inf and self.owner[u][v] < 0:
                        raise ValueError(f"No potential is tight for reachable pair ({u}, {v}).")

    def _set_charts(self, oracle, potentials, cutoff):
        if not isinstance(cutoff, int) or cutoff < 1:
            raise ValueError("The base case cutoff must be a positive integer.")
        self.oracle = oracle
        self.potentials = [tuple(phi) for phi in potentials]
        self.cutoff = cutoff
        self.last_strassen_nodes = 0
        self.build_strassen_nodes = 0
        n = oracle.n
        if not self.potentials:
            raise ValueError("Provide at least one potential.")
        self.owner = [[-1] * n for _ in range(n)]
        for phi in self.potentials:
            if len(phi) != n or not all(isinstance(x, (int, Fraction)) for x in phi):
                raise ValueError("Every potential must contain one exact rational per vertex.")
            if any(phi[e.v] - phi[e.u] > e.length for e in oracle.arcs):
                raise ValueError("The potential difference exceeds an arc length.")

    @classmethod
    def build(cls, n, arcs, demands, potentials, modulus=None, *, normalize=False, cutoff=16):
        """Construct all tables from the graph with fast products and validate coverage.

        Requires a complete potential cover. The running time is O(p(n^log2(7)+m))
        for fixed cutoff. The same O(n^2+pn+m) storage holds during construction.
        """
        base = GeodesicExposure.__new__(GeodesicExposure)
        base._set_input(n, arcs, demands, modulus)
        self = cls.__new__(cls)
        self._set_charts(base, potentials, cutoff)
        ops = _MatrixOps(base._reduce, cutoff)
        bool_ops = _MatrixOps(lambda value: value, cutoff)
        size = 1 << (n - 1).bit_length()
        base.distance = [[inf] * n for _ in range(n)]
        base.paths = [[0] * n for _ in range(n)]

        for color, phi in enumerate(self.potentials):
            order = sorted(range(n), key=lambda v: (phi[v], v))
            rank = {v: i for i, v in enumerate(order)}
            support = [[0] * size for _ in range(size)]
            weights = [[0] * size for _ in range(size)]
            for e in base.arcs:
                if phi[e.v] - phi[e.u] == e.length:
                    i, j = rank[e.u], rank[e.v]
                    support[i][j] = 1
                    weights[i][j] = base._reduce(weights[i][j] + e.weight)
            reachable = bool_ops.closure(support, boolean=True)
            paths = ops.closure(weights)
            for i, u in enumerate(order):
                for j, v in enumerate(order):
                    if reachable[i][j] and self.owner[u][v] < 0:
                        self.owner[u][v] = color
                        base.distance[u][v] = phi[v] - phi[u]
                        base.paths[u][v] = paths[i][j]

        # Every owned pair has a real tight path. The converse follows if this
        # relation contains the arcs and is transitive. These checks use 0/1
        # structural support, independently of the coefficient ring.
        if any(self.owner[e.u][e.v] < 0 for e in base.arcs):
            raise ValueError("No tight path covers an arc's endpoint pair.")
        cover = [[0] * size for _ in range(size)]
        for i in range(n):
            for j in range(n):
                cover[i][j] = int(self.owner[i][j] >= 0)
        composed = bool_ops.boolean_multiply(cover, cover)
        if any(composed[i][j] and not cover[i][j] for i in range(n) for j in range(n)):
            raise ValueError("Tight paths do not cover every reachable pair.")

        base._set_demands(demands, normalize)
        base.response = [[0] * n for _ in range(n)]
        for color, phi in enumerate(self.potentials):
            zt = [[0] * size for _ in range(size)]
            w = [[0] * size for _ in range(size)]
            for u in range(n):
                for v in range(n):
                    if phi[v] - phi[u] == base.distance[u][v]:
                        zt[v][u] = base.paths[u][v]
                    if self.owner[u][v] == color:
                        w[u][v] = base.demand[u][v]
            response = ops.multiply(ops.multiply(zt, w), zt)
            for u in range(n):
                for v in range(n):
                    if phi[v] - phi[u] == base.distance[u][v]:
                        base.response[u][v] = base._reduce(base.response[u][v] + response[u][v])
        self.build_strassen_nodes = ops.strassen_nodes + bool_ops.strassen_nodes
        return self

    def weighted_mass(self, deltas):
        """Return the total path mass after applying the supplied increments."""
        return self._evaluate(deltas, gradient=False)[0]

    def mass_and_gradient(self, deltas):
        """Return the mass and its derivatives at all supplied coordinates."""
        return self._evaluate(deltas, gradient=True)

    def group_exposure(self, vertices):
        """Return the mass meeting the group with both endpoints outside it."""
        marked = set(vertices)
        avoiding = self.weighted_mass(dict.fromkeys(marked, -1))
        return self.oracle._reduce(self.oracle._outside_mass(marked) - avoiding)

    def leave_one_out(self, deltas):
        """Return each mass after the indicated multiplier is reset to one."""
        mass, gradient = self.mass_and_gradient(deltas)
        return {v: self.oracle._reduce(mass - deltas[v] * gradient[v]) for v in deltas}

    def group_leave_one_out(self, vertices):
        """Return group exposure after each possible single-vertex removal."""
        marked = set(vertices)
        avoiding, gradient = self.mass_and_gradient(dict.fromkeys(marked, -1))
        return self.oracle._group_removals(marked, avoiding, gradient)

    def _evaluate(self, deltas, gradient):
        base = self.oracle
        reduce = base._reduce
        for v in deltas:
            base._check_vertex(v)
        self.last_strassen_nodes = 0
        result = base.baseline
        grad = dict.fromkeys(deltas, 0) if gradient else {}
        if not deltas:
            return result, grad

        k = len(deltas)
        size = 1 << (k - 1).bit_length()
        ops = _MatrixOps(reduce, self.cutoff)
        for color, phi in enumerate(self.potentials):
            mark = sorted(deltas, key=lambda v: (phi[v], v))
            delta = [reduce(deltas[v]) for v in mark] + [0] * (size - k)
            g = [[0] * size for _ in range(size)]
            response = [[0] * size for _ in range(size)]
            for i, u in enumerate(mark):
                for j, v in enumerate(mark):
                    if i < j and base.distance[u][v] == phi[v] - phi[u]:
                        g[i][j] = base.paths[u][v]
                    if self.owner[u][v] == color:
                        response[i][j] = base.response[u][v]

            # R=(I-G Delta)^(-1) and K=Delta R. For a tight endpoint pair,
            # every geodesic factor in a marked chain is tight in this color.
            x = [[reduce(value * delta[j]) for j, value in enumerate(row)]
                 for row in g]
            r = ops.closure(x)
            kernel = [[reduce(delta[i] * value) for value in row]
                      for i, row in enumerate(r)]
            result = reduce(result + sum(
                kernel[i][j] * response[i][j] for i in range(k) for j in range(k)))
            if gradient:
                # dK=(I+K G) dDelta R. Contract the left factor with the
                # assigned response matrix, then take one row dot per mark.
                left = ops.multiply(kernel, g)
                for i in range(size):
                    left[i][i] = reduce(left[i][i] + 1)
                weighted = ops.multiply([list(col) for col in zip(*left)], response)
                for i, v in enumerate(mark):
                    grad[v] = reduce(grad[v] + sum(a * b for a, b in zip(weighted[i], r[i])))
        self.last_strassen_nodes = ops.strassen_nodes
        return result, grad
