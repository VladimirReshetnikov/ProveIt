"""Persistent affine point sequences over a caller-specified prime field.

Intervals are zero-based and half-open. NEW is represented by None. Both
trees use AVL joins. The reference compares exact token streams by scanning.
"""

from dataclasses import dataclass
from operator import index


def _solve(columns, target, p):
    """Coefficient tuple in independent columns, or None if inconsistent."""
    k = len(columns)
    rows = [list(row) + [v] for row, v in zip(zip(*columns), target)]
    if k == 0:
        return None if any(target) else ()
    for j in range(k):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inverse = pow(rows[j][j], -1, p)
        rows[j] = [x * inverse % p for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                factor = row[j]
                rows[i] = [(x - factor * y) % p for x, y in zip(row, rows[j])]
    if any(row[-1] for row in rows[k:]):
        return None
    return tuple(row[-1] for row in rows[:k])


def _basis(entries, p):
    selected = []
    columns = []
    for offset, point in entries:
        lifted = point + (1,)
        if _solve(columns, lifted, p) is None:
            selected.append((offset, point))
            columns.append(lifted)
    return tuple(selected)


def _shift(entries, delta):
    return tuple((i + delta, x) for i, x in entries)


def _apply(action, point, p):
    a, b = action
    return tuple((sum(t * x for t, x in zip(row, point)) + v) % p
                 for row, v in zip(a, b))


def _compose(outer, inner, p):
    if inner is None:
        return outer
    a, _ = outer
    c, b = inner
    cols = tuple(zip(*c))
    matrix = tuple(tuple(sum(t * z for t, z in zip(row, col)) % p
                         for col in cols) for row in a)
    return matrix, _apply(outer, b, p)


@dataclass(frozen=True, slots=True)
class _Node:
    size: int
    height: int
    left: object = None
    right: object = None
    value: object = None
    forward: tuple = ()
    backward: tuple = ()
    action: object = None


def _leaf(value, p):
    samples = () if p is None else ((0, value),)
    return _Node(1, 1, value=value, forward=samples, backward=samples)


def _size(t):
    return 0 if t is None else t.size


def _branch(a, b, p):
    if a is None or b is None:
        return b if a is None else a
    f = r = ()
    if p is not None:
        f = _basis(a.forward + _shift(b.forward, a.size), p)
        r = _basis(_shift(b.backward, a.size) + a.backward, p)
    return _Node(a.size + b.size, 1 + max(a.height, b.height), a, b,
                 forward=f, backward=r)


def _acted(t, action, p):
    if t is None or action is None:
        return t
    if t.size == 1:
        return _leaf(_apply(action, t.value, p), p)
    def map_basis(entries):
        return tuple((i, _apply(action, x, p)) for i, x in entries)
    return _Node(t.size, t.height, t.left, t.right,
                 forward=map_basis(t.forward), backward=map_basis(t.backward),
                 action=_compose(action, t.action, p))


def _children(t, p):
    return _acted(t.left, t.action, p), _acted(t.right, t.action, p)


def _balance(a, b, p):
    """Join adjacent siblings with height difference at most two."""
    if a.height > b.height + 1:
        x, y = _children(a, p)
        if x.height >= y.height:
            return _branch(x, _branch(y, b, p), p)
        u, v = _children(y, p)
        return _branch(_branch(x, u, p), _branch(v, b, p), p)
    if b.height > a.height + 1:
        x, y = _children(b, p)
        if y.height >= x.height:
            return _branch(_branch(a, x, p), y, p)
        u, v = _children(x, p)
        return _branch(_branch(a, u, p), _branch(v, y, p), p)
    return _branch(a, b, p)


def _join(a, b, p):
    if a is None or b is None:
        return b if a is None else a
    if a.height > b.height + 1:
        x, y = _children(a, p)
        return _balance(x, _join(y, b, p), p)
    if b.height > a.height + 1:
        x, y = _children(b, p)
        return _balance(_join(a, x, p), y, p)
    return _branch(a, b, p)


def _split(t, i, p):
    if i == 0:
        return None, t
    if i == t.size:
        return t, None
    a, b = _children(t, p)
    if i <= a.size:
        x, y = _split(a, i, p)
        return x, _join(y, b, p)
    x, y = _split(b, i - a.size, p)
    return _join(a, x, p), y


def _token_set(t, pos, value):
    if t.size == 1:
        return _leaf(value, None)
    a, b = t.left, t.right
    if pos < a.size:
        a = _token_set(a, pos, value)
    else:
        b = _token_set(b, pos - a.size, value)
    return _branch(a, b, None)


def _encode(prior, position, point, p):
    coeffs = _solve([x + (1,) for _, x in prior], point + (1,), p)
    if coeffs is None:
        return None
    return tuple((position - j, c) for (j, _), c in zip(prior, coeffs) if c)


def _build(values, lo, hi, p):
    if lo == hi:
        return None
    if lo + 1 == hi:
        return _leaf(values[lo], p)
    mid = (lo + hi) // 2
    return _branch(_build(values, lo, mid, p), _build(values, mid, hi, p), p)


def _values(t, p):
    if t is None:
        return
    stack = [t]
    while stack:
        node = stack.pop()
        if node.size == 1:
            yield node.value
        else:
            a, b = _children(node, p)
            stack.extend((b, a))


class AffineRope:
    """Persistent sequences. Callers supply a prime p and positive dimension d.

    Primality is a precondition. Elements are integer residues; arithmetic
    uses Python integers throughout. Methods return new roots on edits.
    """

    __slots__ = ('d', 'p', '_coords', '_codes')

    def __init__(self, points=(), *, d=2, p=101):
        self.d, self.p = index(d), index(p)
        if d < 1 or p < 2:
            raise ValueError("require a positive dimension and prime modulus")
        pts = [self._point(x) for x in points]
        codes = []
        prior = ()
        for i, point in enumerate(pts):
            codes.append(_encode(prior, i, point, p))
            prior = _basis(((i, point),) + prior, p)
        self._coords = _build(pts, 0, len(pts), p)
        self._codes = _build(codes, 0, len(codes), None)

    def _point(self, x):
        x = tuple(index(v) % self.p for v in x)
        if len(x) != self.d:
            raise ValueError("wrong dimension")
        return x

    def _wrap(self, coords, codes):
        new = object.__new__(type(self))
        new.d, new.p = self.d, self.p
        new._coords, new._codes = coords, codes
        return new

    def _compatible(self, other):
        if (self.d, self.p) != (other.d, other.p):
            raise ValueError("dimension and field must agree")

    def _interval(self, lo, hi):
        lo, hi = index(lo), index(hi)
        if not 0 <= lo <= hi <= len(self):
            raise IndexError("invalid half-open interval")
        return lo, hi

    def __len__(self):
        return _size(self._coords)

    def points(self):
        return list(_values(self._coords, self.p))

    def tokens(self):
        return list(_values(self._codes, None))

    def basis_offsets(self):
        """Indices where the chronological affine rank increases."""
        return () if self._coords is None else tuple(i for i, _ in self._coords.forward)

    def split(self, i):
        i, _ = self._interval(i, i)
        left, right = _split(self._coords, i, self.p)
        a, b = _split(self._codes, i, None)
        if right is not None and i > 0:
            for j, _ in right.forward:
                b = _token_set(b, j, None)
        return self._wrap(left, a), self._wrap(right, b)

    def concat(self, other):
        self._compatible(other)
        if not len(self) or not len(other):
            return other if not len(self) else self
        codes = other._codes
        for j, point in other._coords.forward:
            prefix, _ = _split(other._coords, j, self.p)
            local = () if prefix is None else prefix.backward
            prior = _basis(_shift(local, len(self)) + self._coords.backward, self.p)
            value = _encode(prior, len(self) + j, point, self.p)
            if value is not None:
                codes = _token_set(codes, j, value)
        return self._wrap(_join(self._coords, other._coords, self.p),
                          _join(self._codes, codes, None))

    def subrope(self, lo, hi):
        lo, hi = self._interval(lo, hi)
        prefix, _ = self.split(hi)
        return prefix.split(lo)[1]

    def replace(self, lo, hi, other):
        lo, hi = self._interval(lo, hi)
        self._compatible(other)
        prefix, rest = self.split(lo)
        _, suffix = rest.split(hi - lo)
        return prefix.concat(other).concat(suffix)

    def transform(self, lo, hi, A, b):
        lo, hi = self._interval(lo, hi)
        A, b = tuple(self._point(row) for row in A), self._point(b)
        if len(A) != self.d:
            raise ValueError("wrong matrix shape")
        seen = []
        for row in A:
            if _solve(seen, row, self.p) is not None:
                raise ValueError("affine action must be invertible")
            seen.append(row)
        left, rest = self.split(lo)
        mid, right = rest.split(hi - lo)
        changed = self._wrap(_acted(mid._coords, (A, b), self.p), mid._codes)
        return left.concat(changed).concat(right)

    def lcp(self, other):
        self._compatible(other)
        if self._codes is other._codes:
            return len(self)
        for i, (a, b) in enumerate(zip(_values(self._codes, None),
                                       _values(other._codes, None))):
            if a != b:
                return i
        return min(len(self), len(other))

    def equivalent(self, other):
        self._compatible(other)
        return len(self) == len(other) and self.lcp(other) == len(self)
