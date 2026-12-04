"""Position-aware polynomial-action catenable deques (research reference).

The structural core is Okasaki's implicit catenable deque (1996, section 8.5),
with an implicit noncatenable deque as its buffer.  The new augmentation keeps
flattened positional moments and normalized polynomial/reversal views outside
shared memo cells.  See paper/pcd_paper.pdf for the precise model and proof.

For fixed degree and moment count, end edits and catenation take O(1)
amortized algebraic time under sequential confluent persistence.  Whole actions,
reversal, length, and cached moment reads take O(1) worst-case algebraic time.
Python arbitrary-precision integer arithmetic and garbage collection are not
unit-cost.  This implementation is not a machine-checked proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import comb
from typing import Callable, Iterable, Optional


@dataclass(frozen=True, slots=True)
class Summary:
    n: int
    moments: tuple[int, ...]
    powers: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Tag:
    reverse: bool
    scale: int
    polynomial: tuple[int, ...]


class Algebra:
    """Fixed polynomial degree D and moment degree K, over Z or Z/modulus Z.

    Use the same Algebra instance for deques that will be concatenated.
    Counters record structural/algebraic events, not CPU time or bit operations.
    """

    def __init__(self, degree: int = 2, moment_degree: int = 2,
                 modulus: Optional[int] = None):
        if degree < 0 or moment_degree < 0:
            raise ValueError("degrees must be nonnegative")
        if modulus is not None and modulus < 2:
            raise ValueError("modulus must be at least 2")
        self.degree = degree
        self.moment_degree = moment_degree
        self.modulus = modulus
        self._forcing = False
        self.identity = Tag(False, 1, (0,) * (degree + 1))
        self.reflection = Tag(True, 1, (0,) * (degree + 1))
        self.zero = Summary(0, (0,) * (moment_degree + 1),
                            (0,) * (degree + moment_degree + 1))
        self.counters: dict[str, int] = {}
        self.reset_counters()
        self._empty_d = self._make(DFlat(()), self.zero, 0)
        self._empty_c = self._make(CShallow(self._empty_d), self.zero)

    def reset_counters(self) -> None:
        self.counters = {name: 0 for name in (
            "raw_allocations", "handle_allocations", "thunks_created",
            "thunks_forced", "thunk_attempts", "exposes", "tag_applications", "summary_combines",
            "summary_residuals", "deque_steps", "cat_steps")}

    def _tick(self, name: str) -> None:
        self.counters[name] += 1

    def _norm(self, x: int) -> int:
        return x if self.modulus is None else x % self.modulus

    def _vnorm(self, xs: Iterable[int]) -> tuple[int, ...]:
        return tuple(self._norm(x) for x in xs)

    def shift_moments(self, v: tuple[int, ...], offset: int,
                      sign: int = 1) -> tuple[int, ...]:
        """Moments of coordinates sign*i+offset, without changing the values."""
        powers = [1]
        for _ in range(len(v) - 1):
            powers.append(self._norm(powers[-1] * offset))
        return self._vnorm(sum(comb(j, h) * powers[j-h] * (sign ** h) * v[h]
                               for h in range(j + 1)) for j in range(len(v)))

    def substitute(self, p: tuple[int, ...], offset: int,
                   sign: int = 1) -> tuple[int, ...]:
        """Coefficients of p(sign*X+offset)."""
        powers = [1]
        for _ in range(len(p) - 1):
            powers.append(self._norm(powers[-1] * offset))
        return self._vnorm((sign ** h) * sum(comb(j, h) * powers[j-h] * p[j]
                                             for j in range(h, len(p)))
                           for h in range(len(p)))

    def join_summary(self, left: Summary, right: Summary) -> Summary:
        self._tick("summary_combines")
        m = self.shift_moments(right.moments, left.n)
        g = self.shift_moments(right.powers, left.n)
        return Summary(left.n + right.n,
                       self._vnorm(a+b for a, b in zip(left.moments, m)),
                       self._vnorm(a+b for a, b in zip(left.powers, g)))

    def remove_prefix(self, whole: Summary, prefix: Summary) -> Summary:
        """Exact suffix metadata; this operation never inspects a shape cell."""
        self._tick("summary_residuals")
        assert 0 <= prefix.n <= whole.n
        m = self._vnorm(a-b for a, b in zip(whole.moments, prefix.moments))
        g = self._vnorm(a-b for a, b in zip(whole.powers, prefix.powers))
        return Summary(whole.n-prefix.n, self.shift_moments(m, -prefix.n),
                       self.shift_moments(g, -prefix.n))

    def remove_suffix(self, whole: Summary, suffix: Summary) -> Summary:
        self._tick("summary_residuals")
        n = whole.n - suffix.n
        assert n >= 0
        m = self.shift_moments(suffix.moments, n)
        g = self.shift_moments(suffix.powers, n)
        return Summary(n, self._vnorm(a-b for a, b in zip(whole.moments, m)),
                       self._vnorm(a-b for a, b in zip(whole.powers, g)))

    def act_summary(self, t: Tag, s: Summary) -> Summary:
        moments = (self.shift_moments(s.moments, s.n-1, -1)
                   if t.reverse else s.moments)
        return Summary(s.n, self._vnorm(
            t.scale * moments[j] + sum(t.polynomial[h] * s.powers[j+h]
                                       for h in range(self.degree + 1))
            for j in range(self.moment_degree + 1)), s.powers)

    def compose(self, outer: Tag, inner: Tag, n: int) -> Tag:
        p = (self.substitute(inner.polynomial, n-1, -1)
             if outer.reverse else inner.polynomial)
        return Tag(outer.reverse != inner.reverse,
                   self._norm(outer.scale * inner.scale),
                   self._vnorm(outer.scale*x+y
                               for x, y in zip(p, outer.polynomial)))

    def _restrict(self, t: Tag, output_offset: int) -> Tag:
        return Tag(t.reverse, t.scale,
                   self.substitute(t.polynomial, output_offset))

    def _handle(self, cell: Cell, s: Summary, items: Optional[int],
                tag: Optional[Tag] = None) -> Ref:
        self._tick("handle_allocations")
        return Ref(cell, s, items, self.identity if tag is None else tag)

    def _make(self, raw: object, s: Summary,
              items: Optional[int] = None) -> Ref:
        self._tick("raw_allocations")
        return self._handle(Cell(self, raw=raw), s, items)

    def _delay(self, computation: Callable[[], Ref], summary: Summary,
               items: Optional[int] = None) -> Ref:
        self._tick("thunks_created")
        return self._handle(Cell(self, computation=computation), summary, items)

    def _act(self, q: Ref, t: Tag) -> Ref:
        if q.summary.n == 0 or t == self.identity:
            return q
        self._tick("tag_applications")
        # The cell identity is preserved.  This is not a delayed map operation.
        return self._handle(q.cell, self.act_summary(t, q.summary), q.items,
                            self.compose(t, q.tag, q.summary.n))

    def _rev(self, q: Ref) -> Ref:
        return self._act(q, self.reflection)

    def _parts(self, parts: tuple[Ref, ...], t: Tag,
                offset: int = 0) -> tuple[Ref, ...]:
        """Decorate boundedly many immediate children, in output order."""
        out = []
        for part in (reversed(parts) if t.reverse else parts):
            out.append(self._act(part, self._restrict(t, offset)))
            offset += part.summary.n
        return tuple(out)

    def _expose(self, q: Ref) -> object:
        self._tick("exposes")
        raw = q.cell.force()
        t = q.tag
        if t == self.identity or q.summary.n == 0:
            return raw
        if isinstance(raw, Leaf):
            return Leaf(self._norm(t.scale*raw.value + t.polynomial[0]))
        if isinstance(raw, Pair):
            return Pair(self._parts(raw.children, t))
        if isinstance(raw, DFlat):
            return DFlat(self._parts(raw.digit, t))
        if isinstance(raw, DDeep):
            front, back = ((raw.back, raw.front) if t.reverse
                           else (raw.front, raw.back))
            f = self._parts(front, t)
            front_n = sum(x.summary.n for x in front)
            mid = self._act(raw.middle, self._restrict(t, front_n))
            b = self._parts(back, t, front_n + raw.middle.summary.n)
            return DDeep(f, mid, b)
        if isinstance(raw, CShallow):
            return CShallow(self._act(raw.buffer, t))
        if isinstance(raw, CDeep):
            f, a, m, b, r = self._parts(
                (raw.front, raw.left, raw.middle, raw.right, raw.rear), t)
            return CDeep(f, a, m, b, r)
        if isinstance(raw, Simple):
            return Simple(self._act(raw.buffer, t))
        if isinstance(raw, Compound):
            f, c, r = self._parts((raw.front, raw.center, raw.rear), t)
            return Compound(f, c, r)
        raise TypeError(type(raw))

    def _sum_refs(self, refs: Iterable[Ref]) -> Summary:
        s = self.zero
        for q in refs:
            s = self.join_summary(s, q.summary)
        return s

    def _leaf(self, value: int) -> Ref:
        x = self._norm(value)
        return self._make(Leaf(x), Summary(
            1, (x,) + (0,) * self.moment_degree,
            (1,) + (0,) * (self.degree + self.moment_degree)))

    def _pair(self, a: Ref, b: Ref) -> Ref:
        return self._make(Pair((a, b)), self.join_summary(a.summary, b.summary))

    def _dflat(self, digit: tuple[Ref, ...]) -> Ref:
        assert len(digit) <= 3
        return self._make(DFlat(digit), self._sum_refs(digit), len(digit))

    def _ddeep(self, front: tuple[Ref, ...], middle: Ref,
                back: tuple[Ref, ...]) -> Ref:
        assert 1 <= len(front) <= 3 and 1 <= len(back) <= 3
        assert middle.items is not None
        return self._make(DDeep(front, middle, back),
                          self._sum_refs((*front, middle, *back)),
                          len(front) + 2*middle.items + len(back))

    def _dcons(self, x: Ref, q: Ref) -> Ref:
        self._tick("deque_steps")
        raw = self._expose(q)
        if isinstance(raw, DFlat):
            if len(raw.digit) < 3:
                return self._dflat((x, *raw.digit))
            a, b, c = raw.digit
            return self._ddeep((x, a), self._empty_d, (b, c))
        assert isinstance(raw, DDeep)
        if len(raw.front) < 3:
            return self._ddeep((x, *raw.front), raw.middle, raw.back)
        a, b, c = raw.front
        pair, mid = self._pair(b, c), raw.middle
        assert mid.items is not None
        delayed = self._delay(lambda: self._dcons(pair, mid),
                              self.join_summary(pair.summary, mid.summary),
                              mid.items + 1)
        return self._ddeep((x, a), delayed, raw.back)

    def _dsnoc(self, q: Ref, x: Ref) -> Ref:
        return self._rev(self._dcons(self._rev(x), self._rev(q)))

    def _dhead(self, q: Ref) -> Ref:
        if q.items == 0:
            raise IndexError("empty deque")
        raw = self._expose(q)
        return raw.digit[0] if isinstance(raw, DFlat) else raw.front[0]

    def _dlast(self, q: Ref) -> Ref:
        return self._rev(self._dhead(self._rev(q)))

    def _dtail(self, q: Ref) -> Ref:
        self._tick("deque_steps")
        if q.items == 0:
            raise IndexError("empty deque")
        raw = self._expose(q)
        if isinstance(raw, DFlat):
            return self._dflat(raw.digit[1:])
        assert isinstance(raw, DDeep)
        if len(raw.front) > 1:
            return self._ddeep(raw.front[1:], raw.middle, raw.back)
        mid = raw.middle
        if mid.items == 0:
            return self._dflat(raw.back)
        first = self._dhead(mid)
        pair = self._expose(first)
        assert isinstance(pair, Pair) and mid.items is not None
        delayed = self._delay(lambda: self._dtail(mid),
                              self.remove_prefix(mid.summary, first.summary),
                              mid.items - 1)
        return self._ddeep(pair.children, delayed, raw.back)

    def _dinit(self, q: Ref) -> Ref:
        return self._rev(self._dtail(self._rev(q)))

    def _short_left(self, short: Ref, q: Ref) -> Ref:
        assert short.items is not None and short.items <= 3
        while short.items:
            q = self._dcons(self._dlast(short), q)
            short = self._dinit(short)
        return q

    def _short_right(self, q: Ref, short: Ref) -> Ref:
        assert short.items is not None and short.items <= 3
        while short.items:
            q = self._dsnoc(q, self._dhead(short))
            short = self._dtail(short)
        return q

    def _share(self, left: Ref, right: Ref) -> tuple[Ref, Ref, Ref]:
        bridge = self._dflat((self._dlast(left), self._dhead(right)))
        return self._dinit(left), bridge, self._dtail(right)

    def _cshallow(self, q: Ref) -> Ref:
        return self._make(CShallow(q), q.summary)

    def _cdeep(self, f: Ref, a: Ref, m: Ref, b: Ref, r: Ref) -> Ref:
        assert f.items is not None and f.items >= 3
        assert r.items is not None and r.items >= 3
        assert m.items is not None and m.items >= 2
        return self._make(CDeep(f, a, m, b, r), self._sum_refs((f, a, m, b, r)))

    def _simple(self, q: Ref) -> Ref:
        assert q.items is not None and q.items >= 2
        return self._make(Simple(q), q.summary)

    def _compound(self, f: Ref, c: Ref, r: Ref) -> Ref:
        assert f.items is not None and f.items >= 2
        assert r.items is not None and r.items >= 2
        return self._make(Compound(f, c, r), self._sum_refs((f, c, r)))

    def _ccons(self, x: Ref, q: Ref) -> Ref:
        self._tick("cat_steps")
        raw = self._expose(q)
        if isinstance(raw, CShallow):
            return self._cshallow(self._dcons(x, raw.buffer))
        assert isinstance(raw, CDeep)
        return self._cdeep(self._dcons(x, raw.front), raw.left, raw.middle,
                           raw.right, raw.rear)

    def _csnoc(self, q: Ref, x: Ref) -> Ref:
        return self._rev(self._ccons(self._rev(x), self._rev(q)))

    def _chead(self, q: Ref) -> Ref:
        if q.summary.n == 0:
            raise IndexError("empty deque")
        raw = self._expose(q)
        return self._dhead(raw.buffer if isinstance(raw, CShallow) else raw.front)

    def _clast(self, q: Ref) -> Ref:
        return self._rev(self._chead(self._rev(q)))

    def _replace_head(self, x: Ref, q: Ref) -> Ref:
        self._tick("cat_steps")
        raw = self._expose(q)
        if isinstance(raw, CShallow):
            return self._cshallow(self._dcons(x, self._dtail(raw.buffer)))
        assert isinstance(raw, CDeep)
        return self._cdeep(self._dcons(x, self._dtail(raw.front)), raw.left,
                           raw.middle, raw.right, raw.rear)

    def _ccat(self, x: Ref, y: Ref) -> Ref:
        self._tick("cat_steps")
        if x.summary.n == 0:
            return y
        if y.summary.n == 0:
            return x
        rx, ry = self._expose(x), self._expose(y)
        if isinstance(rx, CShallow) and isinstance(ry, CShallow):
            d, e = rx.buffer, ry.buffer
            assert d.items is not None and e.items is not None
            if d.items < 4:
                return self._cshallow(self._short_left(d, e))
            if e.items < 4:
                return self._cshallow(self._short_right(d, e))
            f, m, r = self._share(d, e)
            return self._cdeep(f, self._empty_c, m, self._empty_c, r)
        if isinstance(rx, CShallow):
            assert isinstance(ry, CDeep)
            d = rx.buffer
            assert d.items is not None
            if d.items < 3:
                return self._cdeep(self._short_left(d, ry.front), ry.left,
                                   ry.middle, ry.right, ry.rear)
            element, a = self._simple(ry.front), ry.left
            delayed = self._delay(lambda: self._ccons(element, a),
                                  self.join_summary(element.summary, a.summary))
            return self._cdeep(d, delayed, ry.middle, ry.right, ry.rear)
        if isinstance(ry, CShallow):
            return self._rev(self._ccat(self._rev(y), self._rev(x)))
        assert isinstance(rx, CDeep) and isinstance(ry, CDeep)
        r1, bridge, f2 = self._share(rx.rear, ry.front)
        e1 = self._compound(rx.middle, rx.right, r1)
        e2 = self._compound(f2, ry.left, ry.middle)
        a, b = rx.left, ry.right
        da = self._delay(lambda: self._csnoc(a, e1),
                         self.join_summary(a.summary, e1.summary))
        db = self._delay(lambda: self._ccons(e2, b),
                         self.join_summary(e2.summary, b.summary))
        return self._cdeep(rx.front, da, bridge, db, ry.rear)

    def _ctail(self, q: Ref) -> Ref:
        self._tick("cat_steps")
        if q.summary.n == 0:
            raise IndexError("empty deque")
        raw = self._expose(q)
        if isinstance(raw, CShallow):
            return self._cshallow(self._dtail(raw.buffer))
        assert isinstance(raw, CDeep)
        f, a, m, b, r = raw.front, raw.left, raw.middle, raw.right, raw.rear
        assert f.items is not None
        f_tail = self._dtail(f)
        if f.items > 3:
            return self._cdeep(f_tail, a, m, b, r)
        if a.summary.n:
            first = self._chead(a)
            cr = self._expose(first)
            rest_summary = self.remove_prefix(a.summary, first.summary)
            if isinstance(cr, Simple):
                front = self._short_left(f_tail, cr.buffer)
                da = self._delay(lambda: self._ctail(a), rest_summary)
                return self._cdeep(front, da, m, b, r)
            assert isinstance(cr, Compound)
            front = self._short_left(f_tail, cr.front)
            center, replacement = cr.center, self._simple(cr.rear)
            new_summary = self.join_summary(center.summary,
                self.join_summary(replacement.summary, rest_summary))
            da = self._delay(lambda: self._ccat(
                center, self._replace_head(replacement, a)), new_summary)
            return self._cdeep(front, da, m, b, r)
        if b.summary.n:
            first = self._chead(b)
            cr = self._expose(first)
            front = self._short_left(f_tail, m)
            db = self._delay(lambda: self._ctail(b),
                              self.remove_prefix(b.summary, first.summary))
            if isinstance(cr, Simple):
                return self._cdeep(front, self._empty_c, cr.buffer, db, r)
            assert isinstance(cr, Compound)
            element, center = self._simple(cr.front), cr.center
            da = self._delay(lambda: self._ccons(element, center),
                              self.join_summary(element.summary, center.summary))
            return self._cdeep(front, da, cr.rear, db, r)
        return self._ccat(self._cshallow(self._short_left(f_tail, m)),
                          self._cshallow(r))

    def _cinit(self, q: Ref) -> Ref:
        return self._rev(self._ctail(self._rev(q)))


class _NeedCell(Exception):
    """Private suspension signal for the explicit evaluation stack."""
    def __init__(self, cell: Cell):
        self.cell = cell


class Cell:
    """A write-once shared shape cache, evaluated in its original frame."""
    __slots__ = ("algebra", "raw", "computation")

    def __init__(self, algebra: Algebra, raw: object = None,
                 computation: Optional[Callable[[], Ref]] = None):
        self.algebra = algebra
        self.raw = raw
        self.computation = computation

    def force(self) -> object:
        if self.computation is None:
            return self.raw
        a = self.algebra
        if a._forcing:
            raise _NeedCell(self)
        # A cold history can contain a long chain of pending carries.  Use an
        # explicit dependency stack rather than the Python call stack.  A local
        # structural operation touches only boundedly many dependencies, so
        # restarting its bounded local body changes costs by a constant factor.
        stack, active = [self], {self}
        a._forcing = True
        try:
            while stack:
                current = stack[-1]
                assert current.computation is not None
                try:
                    a._tick("thunk_attempts")
                    value = a._expose(current.computation())
                except _NeedCell as need:
                    if need.cell in active:
                        raise RuntimeError("cyclic structural thunk") from None
                    stack.append(need.cell)
                    active.add(need.cell)
                else:
                    # Store the constructor in the original captured frame;
                    # an external view is applied only by its own _expose.
                    current.raw = value
                    current.computation = None
                    a._tick("thunks_forced")
                    active.remove(current)
                    stack.pop()
        finally:
            a._forcing = False
        return self.raw


@dataclass(frozen=True, slots=True)
class Ref:
    cell: Cell
    summary: Summary
    items: Optional[int]
    tag: Tag


@dataclass(frozen=True, slots=True)
class Leaf:
    value: int


@dataclass(frozen=True, slots=True)
class Pair:
    children: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class DFlat:
    digit: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class DDeep:
    front: tuple[Ref, ...]
    middle: Ref
    back: tuple[Ref, ...]


@dataclass(frozen=True, slots=True)
class CShallow:
    buffer: Ref


@dataclass(frozen=True, slots=True)
class CDeep:
    front: Ref
    left: Ref
    middle: Ref
    right: Ref
    rear: Ref


@dataclass(frozen=True, slots=True)
class Simple:
    buffer: Ref


@dataclass(frozen=True, slots=True)
class Compound:
    front: Ref
    center: Ref
    rear: Ref


@dataclass(frozen=True, slots=True)
class Deque:
    algebra: Algebra
    _root: Ref

    @classmethod
    def empty(cls, algebra: Optional[Algebra] = None) -> Deque:
        alg = Algebra() if algebra is None else algebra
        return cls(alg, alg._empty_c)

    @classmethod
    def from_iterable(cls, values: Iterable[int],
                      algebra: Optional[Algebra] = None) -> Deque:
        q = cls.empty(algebra)
        for value in values:
            q = q.push_back(value)
        return q

    def __len__(self) -> int:
        return self._root.summary.n

    @property
    def length(self) -> int:
        """Unbounded Python length; unlike len(), not restricted by Py_ssize_t."""
        return self._root.summary.n

    def moments(self) -> tuple[int, ...]:
        return self._root.summary.moments

    def push_front(self, value: int) -> Deque:
        a = self.algebra
        return Deque(a, a._ccons(a._leaf(value), self._root))

    def push_back(self, value: int) -> Deque:
        a = self.algebra
        return Deque(a, a._csnoc(self._root, a._leaf(value)))

    def peek_front(self) -> int:
        a = self.algebra
        leaf = a._expose(a._chead(self._root))
        assert isinstance(leaf, Leaf)
        return leaf.value

    def peek_back(self) -> int:
        a = self.algebra
        leaf = a._expose(a._clast(self._root))
        assert isinstance(leaf, Leaf)
        return leaf.value

    def pop_front(self) -> tuple[int, Deque]:
        value = self.peek_front()
        return value, Deque(self.algebra, self.algebra._ctail(self._root))

    def pop_back(self) -> tuple[int, Deque]:
        value = self.peek_back()
        return value, Deque(self.algebra, self.algebra._cinit(self._root))

    def concat(self, other: Deque) -> Deque:
        if self.algebra is not other.algebra:
            raise ValueError("concatenation requires the same Algebra instance")
        return Deque(self.algebra, self.algebra._ccat(self._root, other._root))

    def apply(self, scale: int, coefficients: Iterable[int]) -> Deque:
        a = self.algebra
        p = tuple(coefficients)
        if len(p) > a.degree + 1:
            raise ValueError("polynomial exceeds the configured degree")
        p += (0,) * (a.degree + 1 - len(p))
        tag = Tag(False, a._norm(scale), a._vnorm(p))
        return Deque(a, a._act(self._root, tag))

    def reverse(self) -> Deque:
        return Deque(self.algebra, self.algebra._rev(self._root))

    def to_list(self) -> list[int]:
        out, q = [], self
        while q.length:
            x, q = q.pop_front()
            out.append(x)
        return out


if __name__ == "__main__":
    algebra = Algebra(degree=2, moment_degree=2)
    left = Deque.from_iterable([10, 20, 30], algebra).apply(1, [0, 2])
    right = Deque.from_iterable([7, 8], algebra).apply(0, [1, 3])
    q = left.concat(right).reverse().apply(1, [0, 1])
    print(q.to_list())
    print(q.moments())
