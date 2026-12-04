"""Exact rational reference for fixed-rank polylogarithmic scenario queries.

The number of directions and facet tests grows rapidly with the link count.
The implementation is intended for small ranks. Only the standard library is
needed. Inputs must use integers or fractions.Fraction for exact arithmetic.
"""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations

from overlay import OverlayResult, _virtual_tree
from two_chords import _Group


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _eliminate(rows, width):
    """Row-reduce over the rationals, considering just the first width columns."""
    a = [list(row) for row in rows]
    pivots = []
    for col in range(width):
        i = len(pivots)
        p = next((t for t in range(i, len(a)) if a[t][col]), None)
        if p is None:
            continue
        a[p], a[i] = a[i], a[p]
        scale = a[i][col]
        a[i] = [Fraction(x, scale) for x in a[i]]
        for t in range(len(a)):
            if t != i and a[t][col]:
                scale = a[t][col]
                a[t] = [x - scale * y for x, y in zip(a[t], a[i])]
        pivots.append(col)
    return a, pivots


def _canonical(row):
    scale = next(x for x in row if x)
    return tuple(Fraction(x, scale) for x in row)


def _normals(rows, dim):
    """Candidate facet normals of the subgradient zonotope, including degeneracies.

    Add a cube of width epsilon. Each facet of this full-dimensional zonotope
    is parallel to dim-1 independent generators, drawn from the original
    directions and the cube axes. The finite list of normals works for all
    epsilon; letting it decrease to zero gives the same test for the original
    zonotope. Lower and upper supports handle opposite normals simultaneously.
    """
    basis = [tuple(int(i == j) for i in range(dim)) for j in range(dim)]
    dirs = set(basis) | {_canonical(row) for row in rows}
    normals = set()
    for system in combinations(sorted(dirs), dim - 1):
        reduced, pivots = _eliminate(system, dim)
        if len(pivots) != dim - 1:
            continue
        free = next(j for j in range(dim) if j not in pivots)
        v = [0] * dim
        v[free] = 1
        for i, p in enumerate(pivots):
            v[p] = -reduced[i][free]
        normals.add(_canonical(v))
    return tuple(normals)


class _Profile:
    """Sum of shifted absolute-deviation path histograms in one direction."""

    def __init__(self):
        self.parts = []  # (histogram, additive argument shift, sorted candidate sites)

    def slopes(self, arg):
        lower = upper = 0
        for measure, shift, _ in self.parts:
            z = arg + shift
            keys = measure.index._keys
            below, _ = measure.prefix(bisect_left(keys, z))
            upto, _ = measure.prefix(bisect_right(keys, z))
            lower += 2 * below - measure.weight
            upper += 2 * upto - measure.weight
        return lower, upper


def _zonotope_side(terms, point, direction, facet_cache):
    """Return -1 for optimal projections below the plane, +1 above, or 0 at point."""
    dim = len(point)
    rows = tuple(row for _, row, _ in terms)
    key = (dim, rows)
    if key not in facet_cache:
        facet_cache[key] = _normals(rows, dim)
    bounds = [g.slopes(_dot(row, point) + shift) for g, row, shift in terms]
    lo = hi = None
    for normal in facet_cache[key]:
        lower = upper = 0
        for row, (left, right) in zip(rows, bounds):
            coeff = _dot(normal, row)
            a, b = coeff * left, coeff * right
            lower += min(a, b)
            upper += max(a, b)
        denom = _dot(normal, direction)
        if not denom:
            assert lower <= 0 <= upper
            continue
        a, b = sorted((Fraction(lower, denom), Fraction(upper, denom)))
        lo = a if lo is None else max(lo, a)
        hi = b if hi is None else min(hi, b)
    assert lo is not None and hi is not None and lo <= hi
    if lo > 0:
        return -1
    if hi < 0:
        return 1
    return 0


def _feasible_cell(constraints, dim):
    """Find a feasible point by vertex enumeration modulo the common lineality."""
    _, cols = _eliminate([row for row, _ in constraints], dim)
    rank = len(cols)
    if not rank:
        return (0,) * dim
    # The selected columns span the full column space. Setting the remaining
    # coordinates to zero preserves every achievable vector of row arguments.
    rows = [(tuple(row[c] for c in cols), b) for row, b in constraints]
    for basis in combinations(rows, rank):
        mat, pivots = _eliminate([(*a, b) for a, b in basis], rank)
        if len(pivots) != rank:
            continue
        point = tuple(r[-1] for r in mat)
        if all(_dot(a, point) <= b for a, b in rows):
            result = [0] * dim
            for c, v in zip(cols, point):
                result[c] = v
            return tuple(result)
    raise AssertionError("a nonempty pointed polyhedron must have a vertex")


def _solve(terms, dim, facet_cache):
    terms = [(g, r, c) for g, r, c in terms if any(r)]
    if not terms:
        return (0,) * dim
    constraints = []
    for group, direction, offset in terms:
        # Keep all rank windows implicit. The actual site equals keys[i]-shift.
        windows = [(keys, shift, 0, len(keys)) for _, shift, keys in group.parts]
        last_low = last_high = None
        while windows:
            medians = sorted((keys[(l + r) // 2] - d, r - l)
                             for keys, d, l, r in windows)
            total = sum(weight for _, weight in medians)
            seen = 0
            for pivot, weight in medians:
                seen += weight
                if 2 * seen >= total:
                    break
            col = next(j for j, value in enumerate(direction) if value)
            free = [j for j in range(dim) if j != col]
            intercept = Fraction(pivot - offset, direction[col])
            factors = tuple(-Fraction(direction[j], direction[col]) for j in free)
            subterms = []
            for g, row, c in terms:
                adjusted = tuple(row[j] + row[col] * f for j, f in zip(free, factors))
                subterms.append((g, adjusted, c + row[col] * intercept))
            small = _solve(subterms, dim - 1, facet_cache)
            point = list(small)
            point.insert(col, intercept + _dot(factors, small))
            side = _zonotope_side(terms, point, direction, facet_cache)
            if side == 0:
                return tuple(point)
            new_windows = []
            for keys, d, l, r in windows:
                if side < 0:
                    r = bisect_left(keys, pivot + d, l, r)
                else:
                    l = bisect_right(keys, pivot + d, l, r)
                if l < r:
                    new_windows.append((keys, d, l, r))
            windows = new_windows
            if side < 0:
                last_high = pivot
            else:
                last_low = pivot
        if last_high is not None:
            constraints.append((direction, last_high - offset))
        if last_low is not None:
            constraints.append((tuple(-v for v in direction), offset - last_low))
    # Every minimizer is strictly inside all finite slab boundaries; otherwise
    # an earlier equality test would have returned it. The objective is affine
    # on the cell and stationary at an interior minimum, hence constant there.
    return _feasible_cell(constraints, dim)


def solve_fixed_rank(index, links=(), edits=()):
    """Return exact minimum cost, signed symmetric link flows and path increments."""
    links = list(links)
    h = len(links)
    for u, v, p in links:
        if not 0 <= u < index.n or not 0 <= v < index.n or p < 0:
            raise ValueError("invalid shortcut")
    net = {}
    for v, delta in edits:
        if not 0 <= v < index.n:
            raise ValueError("invalid edited vertex")
        net[v] = net.get(v, 0) + delta
    if sum(net.values()):
        raise ValueError("balance edits must sum to zero")
    net = {v: d for v, d in net.items() if d}
    vertices, parents = _virtual_tree(index, set(net) | {z for u,v,_ in links for z in (u,v)})
    groups = {}
    paths = []
    for child in reversed(vertices[1:]):
        p = parents[child]
        shift = net.get(child, 0)
        net[p] = net.get(p, 0) + shift
        row = tuple(int(index.ancestor(child, v)) - int(index.ancestor(child, u))
                    for u, v, _ in links)
        paths.append((p, child, shift, row))
        if any(row):
            profile = groups.setdefault(row, _Profile())
            roots = ((index._minus[child], 1), (index._minus[p], -1))
            profile.parts.append((_Group(index, roots, 0), shift, index._keys))
    for i, (_, _, price) in enumerate(links):
        row = tuple(int(i == j) for j in range(h))
        profile = groups.setdefault(row, _Profile())
        profile.parts.append((_Group(index, (), price), 0, (0,)))
    flows = _solve([(g, r, 0) for r, g in groups.items()], h, {})
    cost = index.base_cost + sum(p * abs(x) for (_, _, p), x in zip(links, flows))
    witness = []
    for p, v, shift, row in paths:
        change = shift + _dot(row, flows)
        cost += index.path_cost(p, v, change) - index.path_cost(p, v, 0)
        witness.append((p, v, change))
    return OverlayResult(cost, flows, tuple(witness))
