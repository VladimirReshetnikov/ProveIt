"""Persistent Mobius rope with an exact, deliberately simple string backend.

The coordinate and token AVL trees implement logarithmic edits. Token LCP is
an exact iterator scan, NOT the GKK constant-time LCP backend in the paper.
Replace TokenBackend with that interface to obtain the dynamic query theorem.
The standalone static_index module implements the fast frozen-query theorem.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import zip_longest
from typing import Any, Iterator

from projective import (
    QQ, apply_matrix, compose_matrices, encode, inverse_matrix,
    normalize_matrix, normalize_point, step, witness,
)


@dataclass(frozen=True, slots=True)
class Node:
    size: int
    height: int
    left: Node | None
    right: Node | None
    value: Any
    head: tuple  # first occurrence of the first <= 3 distinct values
    tail: tuple  # last occurrence of the last <= 3 distinct values, newest first
    tag: tuple | None = None
    rev: bool = False


def size(t: Node | None) -> int:
    return 0 if t is None else t.size


def height(t: Node | None) -> int:
    return 0 if t is None else t.height


def unique3(records):
    result = []
    for position, value in records:
        if all(value != old for _, old in result):
            result.append((position, value))
            if len(result) == 3:
                break
    return tuple(result)


class AVL:
    """Immutable leaf-oriented AVL join tree; optional lazy projective actions."""

    def __init__(self, field=None):
        self.field = field
        self.created = 0
        self.summary_actions = 0

    def _node(self, *args, **kwargs):
        self.created += 1
        return Node(*args, **kwargs)

    def leaf(self, value):
        record = ((0, value),)
        return self._node(1, 1, None, None, value, record, record)

    def build(self, values):
        values = list(values)

        def rec(lo, hi):
            if lo == hi:
                return None
            if hi - lo == 1:
                return self.leaf(values[lo])
            mid = (lo + hi) // 2
            return self._make(rec(lo, mid), rec(mid, hi))

        return rec(0, len(values))

    def _make(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        shifted_head = tuple((i + a.size, x) for i, x in b.head)
        shifted_tail = tuple((i + a.size, x) for i, x in b.tail)
        return self._node(
            a.size + b.size, 1 + max(a.height, b.height), a, b, None,
            unique3(a.head + shifted_head), unique3(shifted_tail + a.tail),
        )

    def act(self, t, matrix):
        matrix = normalize_matrix(matrix, self.field)
        if t is None:
            return None
        if self.field is None:
            raise TypeError("Actions are only defined for the coordinate tree.")
        if t.size == 1:
            self.summary_actions += 1
            return self.leaf(apply_matrix(matrix, t.value, self.field))
        self.summary_actions += len(t.head) + len(t.tail)
        head = tuple((i, apply_matrix(matrix, x, self.field)) for i, x in t.head)
        tail = tuple((i, apply_matrix(matrix, x, self.field)) for i, x in t.tail)
        tag = matrix if t.tag is None else compose_matrices(matrix, t.tag, self.field)
        return self._node(t.size, t.height, t.left, t.right, None,
                          head, tail, tag, t.rev)

    def reverse(self, t):
        if t is None or t.size == 1:
            return t
        head = tuple((t.size - 1 - i, x) for i, x in t.tail)
        tail = tuple((t.size - 1 - i, x) for i, x in t.head)
        return self._node(t.size, t.height, t.right, t.left, None,
                          head, tail, t.tag, not t.rev)

    def _children(self, t):
        assert t is not None and t.left is not None and t.right is not None
        a, b = t.left, t.right
        if t.tag is not None:
            a, b = self.act(a, t.tag), self.act(b, t.tag)
        if t.rev:
            a, b = self.reverse(a), self.reverse(b)
        return a, b

    def _balance(self, a, b):
        delta = height(a) - height(b)
        if delta > 1:
            aa, ab = self._children(a)
            if height(aa) >= height(ab):
                return self._make(aa, self._make(ab, b))
            aba, abb = self._children(ab)
            return self._make(self._make(aa, aba), self._make(abb, b))
        if delta < -1:
            ba, bb = self._children(b)
            if height(bb) >= height(ba):
                return self._make(self._make(a, ba), bb)
            baa, bab = self._children(ba)
            return self._make(self._make(a, baa), self._make(bab, bb))
        return self._make(a, b)

    def join(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        if a.height > b.height + 1:
            aa, ab = self._children(a)
            return self._balance(aa, self.join(ab, b))
        if b.height > a.height + 1:
            ba, bb = self._children(b)
            return self._balance(self.join(a, ba), bb)
        return self._make(a, b)

    def split(self, t, k):
        if not 0 <= k <= size(t):
            raise IndexError(k)
        if k == 0:
            return None, t
        if k == t.size:
            return t, None
        a, b = self._children(t)
        if k < a.size:
            x, y = self.split(a, k)
            return x, self.join(y, b)
        if k == a.size:
            return a, b
        x, y = self.split(b, k - a.size)
        return self.join(a, x), y

    def slice(self, t, lo, hi):
        if not 0 <= lo <= hi <= size(t):
            raise IndexError((lo, hi))
        left, _ = self.split(t, hi)
        _, result = self.split(left, lo)
        return result

    def get(self, t, index):
        if not 0 <= index < size(t):
            raise IndexError(index)
        while t.size > 1:
            a, b = self._children(t)
            if index < a.size:
                t = a
            else:
                index -= a.size
                t = b
        return t.value

    def set(self, t, index, value):
        if not 0 <= index < size(t):
            raise IndexError(index)
        if t.size == 1:
            return self.leaf(value)
        a, b = self._children(t)
        if index < a.size:
            return self._make(self.set(a, index, value), b)
        return self._make(a, self.set(b, index - a.size, value))

    def values(self, t) -> Iterator:
        if t is None:
            return
        if t.size == 1:
            yield t.value
        else:
            a, b = self._children(t)
            yield from self.values(a)
            yield from self.values(b)

    def check(self, t):
        """Expensive invariant check, only used in tests."""
        if t is None:
            return
        if t.size == 1:
            assert t.height == 1 and t.left is None and t.right is None
            assert t.head == t.tail == ((0, t.value),)
            return
        a, b = self._children(t)
        self.check(a)
        self.check(b)
        assert abs(a.height - b.height) <= 1
        assert t.height == 1 + max(a.height, b.height)
        assert t.size == a.size + b.size
        expected = self._make(a, b)
        assert t.head == expected.head and t.tail == expected.tail


class TokenBackend(AVL):
    """Exact persistent string interface; this prototype scans for LCP."""

    def __init__(self):
        super().__init__()
        self.comparisons = 0

    def lcp(self, a, b):
        if a is b:
            return size(a)
        result = 0
        for x, y in zip(self.values(a), self.values(b)):
            self.comparisons += 1
            if x != y:
                break
            result += 1
        return result

    def equal(self, a, b):
        return size(a) == size(b) and self.lcp(a, b) == size(a)


@dataclass(frozen=True, slots=True)
class Version:
    coords: Node | None
    forward: Node | None
    backward: Node | None
    owner: object

    def __len__(self):
        return size(self.coords)


class MobiusRope:
    """Arena of fully persistent versions; a returned version never invalidates inputs."""

    def __init__(self, field=QQ):
        self.field = field
        self.points = AVL(field)
        self.tokens = TokenBackend()
        self.repair_candidates = 0
        self.repairs = 0

    def _check_owner(self, *versions):
        if any(v.owner is not self for v in versions):
            raise ValueError("Versions must belong to the same arena.")

    def make(self, values):
        data = tuple(normalize_point(x, self.field) for x in values)
        return Version(self.points.build(data), self.tokens.build(encode(data, self.field)),
                       self.tokens.build(encode(data[::-1], self.field)), self)

    def values(self, v):
        self._check_owner(v)
        return tuple(self.points.values(v.coords))

    def code(self, v):
        self._check_owner(v)
        return tuple(self.tokens.values(v.forward))

    def _join_code(self, a, acode, b, bcode):
        if a is None:
            return bcode
        if b is None:
            return acode
        patched = bcode
        for index, x in b.head:
            self.repair_candidates += 1
            prefix = self.points.slice(b, 0, index)
            local = () if prefix is None else prefix.tail
            incoming = unique3(local + a.tail)
            token, _ = step(tuple(value for _, value in incoming), x, self.field)
            if self.tokens.get(patched, index) != token:
                self.repairs += 1
                patched = self.tokens.set(patched, index, token)
        return self.tokens.join(acode, patched)

    def concat(self, a, b):
        self._check_owner(a, b)
        forward = self._join_code(a.coords, a.forward, b.coords, b.forward)
        ra, rb = self.points.reverse(a.coords), self.points.reverse(b.coords)
        backward = self._join_code(rb, b.backward, ra, a.backward)
        return Version(self.points.join(a.coords, b.coords), forward, backward, self)

    def _reset(self, code, coords):
        if coords is None:
            return code
        for index, _ in coords.head:
            self.repair_candidates += 1
            if self.tokens.get(code, index) != ("N",):
                self.repairs += 1
                code = self.tokens.set(code, index, ("N",))
        return code

    def split(self, v, k):
        self._check_owner(v)
        if not 0 <= k <= len(v):
            raise IndexError(k)
        a, b = self.points.split(v.coords, k)
        fa, fb = self.tokens.split(v.forward, k)
        rb, ra = self.tokens.split(v.backward, len(v) - k)
        fb = self._reset(fb, b)
        ra = self._reset(ra, self.points.reverse(a))
        return Version(a, fa, ra, self), Version(b, fb, rb, self)

    def slice(self, v, lo, hi):
        if not 0 <= lo <= hi <= len(v):
            raise IndexError((lo, hi))
        a, _ = self.split(v, hi)
        _, result = self.split(a, lo)
        return result

    def splice(self, v, lo, hi, replacement):
        self._check_owner(v, replacement)
        if not 0 <= lo <= hi <= len(v):
            raise IndexError((lo, hi))
        a, tail = self.split(v, lo)
        _, b = self.split(tail, hi - lo)
        return self.concat(self.concat(a, replacement), b)

    def set(self, v, index, value):
        if not 0 <= index < len(v):
            raise IndexError(index)
        return self.splice(v, index, index + 1, self.make([value]))

    def act(self, v, matrix):
        self._check_owner(v)
        # Validate before creating any public version, including empty inputs.
        matrix = normalize_matrix(matrix, self.field)
        return Version(self.points.act(v.coords, matrix), v.forward, v.backward, self)

    def act_range(self, v, lo, hi, matrix):
        if not 0 <= lo <= hi <= len(v):
            raise IndexError((lo, hi))
        matrix = normalize_matrix(matrix, self.field)
        a, tail = self.split(v, lo)
        middle, b = self.split(tail, hi - lo)
        return self.concat(self.concat(a, self.act(middle, matrix)), b)

    def reverse(self, v):
        self._check_owner(v)
        return Version(self.points.reverse(v.coords), v.backward, v.forward, self)

    def reverse_range(self, v, lo, hi):
        if not 0 <= lo <= hi <= len(v):
            raise IndexError((lo, hi))
        a, tail = self.split(v, lo)
        middle, b = self.split(tail, hi - lo)
        return self.concat(self.concat(a, self.reverse(middle)), b)

    def equal(self, a, b):
        self._check_owner(a, b)
        return self.tokens.equal(a.forward, b.forward)

    def lcp(self, a, b):
        self._check_owner(a, b)
        return self.tokens.lcp(a.forward, b.forward)

    def lce(self, a, i, b, j, limit=None):
        self._check_owner(a, b)
        if not 0 <= i <= len(a) or not 0 <= j <= len(b):
            raise IndexError((i, j))
        cap = min(len(a) - i, len(b) - j)
        if limit is not None:
            if limit < 0:
                raise ValueError("The limit must be nonnegative.")
            cap = min(cap, limit)
        return self.lcp(self.slice(a, i, i + cap), self.slice(b, j, j + cap))

    def witness(self, a, b):
        if not self.equal(a, b):
            return None
        if a.coords is None:
            return (1, 0, 0, 1)
        xs = [x for _, x in a.coords.head]
        ys = [y for _, y in b.coords.head]
        return witness(xs, ys, self.field)

    def fixed_map_equal(self, a, b, matrix):
        inverse_matrix(matrix, self.field)
        if not self.equal(a, b):
            return False
        if a.coords is None:
            return True
        return all(apply_matrix(matrix, x, self.field) == y
                   for (_, x), (_, y) in zip(a.coords.head, b.coords.head))

    def pieces(self, a, b):
        """Fewest nonempty aligned blocks admitting a projectivity, with witnesses."""
        if len(a) != len(b):
            raise ValueError("Aligned sequences must have equal length.")
        out = []
        pos = 0
        while pos < len(a):
            length = self.lce(a, pos, b, pos)
            assert length > 0
            aa, bb = self.slice(a, pos, pos + length), self.slice(b, pos, pos + length)
            out.append((pos, pos + length, self.witness(aa, bb)))
            pos += length
        return out

    def check(self, v):
        self._check_owner(v)
        self.points.check(v.coords)
        self.tokens.check(v.forward)
        self.tokens.check(v.backward)
        values = self.values(v)
        assert self.code(v) == encode(values, self.field)
        assert tuple(self.tokens.values(v.backward)) == encode(values[::-1], self.field)
