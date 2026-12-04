"""GaugeChain: fully persistent ropes of matrix factors with polynomial frames.

A gauge H acts on a zero-based chain by

    A[i] <- H(i)^(-1) A[i] H(i + 1).

H is unit upper triangular and deg(H[i,j]) <= r*(j-i).  This family is
closed under multiplication, inversion, and shifts of the argument.  The
product of an entire block changes only at its two endpoints.  The factors
themselves may be arbitrary, including singular matrices.

All matrices, gauges, and rope nodes are immutable.  A Context fixes the
matrix dimension, polynomial degree parameter, and coefficient ring.  Use
one Context object for objects that will be combined.  Context statistics
are mutable instrumentation and have no effect on logical values.

The rope is a deterministic, leaf-oriented AVL tree.  With m and r fixed,
and counting exact coefficient-ring operations at unit cost, whole-chain
gauge application and product access are O(1); positional edits, split,
concatenation, range products, and range gauge application are O(log(n+2))
worst case, including branching and self-concatenation.  Integer mode has
the usual additional cost of growing integer operands.  No reversal API is
provided: ordinary reversal is not compatible with the telescoping law.

The only standard-library dependencies are dataclasses and typing.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Iterator, Mapping, Sequence

Matrix = tuple[tuple[int, ...], ...]
Polynomial = tuple[int, ...]
PolynomialMatrix = tuple[tuple[Polynomial, ...], ...]


@dataclass(slots=True)
class Stats:
    """Operation counts; call Context.reset_stats() before a measured workload."""

    node_visits: int = 0
    allocations: int = 0
    matrix_multiplications: int = 0
    matrix_inversions: int = 0
    tag_applications: int = 0
    tag_compositions: int = 0
    tag_shifts: int = 0
    tag_evaluations: int = 0
    tag_inversions: int = 0
    polynomial_multiplications: int = 0

    def reset(self) -> None:
        for name in self.__dataclass_fields__:
            setattr(self, name, 0)

    def snapshot(self) -> dict[str, int]:
        return {name: getattr(self, name) for name in self.__dataclass_fields__}


@dataclass(frozen=True, slots=True, eq=False)
class Context:
    """Fixed algebra. modulus=None means Z; a positive modulus means Z/modulus Z."""

    m: int = 3
    r: int = 1
    modulus: int | None = 1_000_003
    stats: Stats = field(default_factory=Stats, compare=False, repr=False)
    _identity: Matrix = field(init=False, compare=False, repr=False)
    _identity_tag: Gauge = field(init=False, compare=False, repr=False)

    def __post_init__(self) -> None:
        if not isinstance(self.m, int) or self.m < 1:
            raise ValueError("m must be a positive integer")
        if not isinstance(self.r, int) or self.r < 0:
            raise ValueError("r must be a nonnegative integer")
        if self.modulus is not None and (
            not isinstance(self.modulus, int) or self.modulus < 1
        ):
            raise ValueError("modulus must be a positive integer, or None")
        one = self.normalize(1)
        ident = tuple(tuple(one if i == j else 0 for j in range(self.m))
                      for i in range(self.m))
        object.__setattr__(self, "_identity", ident)
        one_poly = self._poly((one,))
        entries = tuple(tuple(one_poly if i == j else () for j in range(self.m))
                        for i in range(self.m))
        object.__setattr__(self, "_identity_tag", Gauge(self, entries))

    @property
    def tag_capacity(self) -> int:
        """Maximum coefficient slots, including the m fixed diagonal units."""
        return self.m + sum(self.r * (j - i) + 1
                            for i in range(self.m) for j in range(i + 1, self.m))

    def reset_stats(self) -> None:
        self.stats.reset()

    def normalize(self, x: int) -> int:
        if not isinstance(x, int):
            raise TypeError("coefficients and matrix entries must be Python integers")
        return x if self.modulus is None else x % self.modulus

    def matrix(self, rows: Iterable[Iterable[int]]) -> Matrix:
        result = tuple(tuple(self.normalize(x) for x in row) for row in rows)
        if len(result) != self.m or any(len(row) != self.m for row in result):
            raise ValueError(f"a factor must be a {self.m} by {self.m} matrix")
        return result

    def identity_matrix(self) -> Matrix:
        return self._identity

    def identity_gauge(self) -> Gauge:
        return self._identity_tag

    def gauge(self, upper: Mapping[tuple[int, int], Sequence[int] | int]) -> Gauge:
        """Construct H from strict-upper entries, with coefficients in ascending degree.

        Example: ctx.gauge({(0,1): (2,3), (1,2): (0,1)}) sets
        H_01(t)=2+3t and H_12(t)=t.  Unspecified upper entries are zero.
        """
        one = self._poly((1,))
        entries = [[one if i == j else () for j in range(self.m)]
                   for i in range(self.m)]
        for (i, j), coefficients in upper.items():
            if not (0 <= i < j < self.m):
                raise ValueError("gauge entries must have 0 <= i < j < m")
            p = self._poly((coefficients,) if isinstance(coefficients, int)
                           else coefficients)
            if len(p) > self.r * (j - i) + 1:
                raise ValueError(f"entry ({i},{j}) exceeds degree r*(j-i)")
            entries[i][j] = p
        return Gauge(self, tuple(tuple(row) for row in entries))

    def multiply(self, a: Matrix, b: Matrix) -> Matrix:
        """Ordered dense matrix multiplication in this Context's ring."""
        self.stats.matrix_multiplications += 1
        m = self.m
        return tuple(tuple(self.normalize(sum(a[i][k] * b[k][j] for k in range(m)))
                           for j in range(m)) for i in range(m))

    def inverse_unitriangular(self, a: Matrix) -> Matrix:
        """Exact unit-upper-triangular inverse, without division."""
        self.stats.matrix_inversions += 1
        m = self.m
        one = self.normalize(1)
        if len(a) != m or any(len(row) != m for row in a):
            raise ValueError("wrong matrix dimensions")
        if any(a[i][j] != (one if i == j else 0)
               for i in range(m) for j in range(i + 1)):
            raise ValueError("matrix is not unit upper triangular")
        out = [[one if i == j else 0 for j in range(m)] for i in range(m)]
        for gap in range(1, m):
            for i in range(m - gap):
                j = i + gap
                out[i][j] = self.normalize(-sum(a[i][k] * out[k][j]
                                                for k in range(i + 1, j + 1)))
        return tuple(tuple(row) for row in out)

    def _poly(self, values: Iterable[int]) -> Polynomial:
        a = [self.normalize(x) for x in values]
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def _padd(self, a: Polynomial, b: Polynomial) -> Polynomial:
        return self._poly((a[i] if i < len(a) else 0) +
                          (b[i] if i < len(b) else 0)
                          for i in range(max(len(a), len(b))))

    def _pneg(self, a: Polynomial) -> Polynomial:
        return self._poly(-x for x in a)

    def _pmul(self, a: Polynomial, b: Polynomial) -> Polynomial:
        self.stats.polynomial_multiplications += 1
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return self._poly(out)


@dataclass(frozen=True, slots=True)
class Gauge:
    """A bounded unitriangular polynomial frame; all coefficients are immutable."""

    context: Context
    coefficients: PolynomialMatrix

    def __post_init__(self) -> None:
        ctx = self.context
        if len(self.coefficients) != ctx.m or any(
            len(row) != ctx.m for row in self.coefficients
        ):
            raise ValueError("a gauge must have m by m polynomial entries")
        normalized = tuple(tuple(ctx._poly(p) for p in row)
                           for row in self.coefficients)
        unit = ctx._poly((1,))
        for i in range(ctx.m):
            for j in range(ctx.m):
                p = normalized[i][j]
                if i > j and p:
                    raise ValueError("a gauge must be upper triangular")
                if i == j and p != unit:
                    raise ValueError("a gauge must have unit diagonal")
                if i < j and len(p) > ctx.r * (j - i) + 1:
                    raise ValueError("polynomial degree exceeds r*(j-i)")
        object.__setattr__(self, "coefficients", normalized)

    @property
    def coefficient_count(self) -> int:
        return sum(len(p) for row in self.coefficients for p in row)

    @property
    def degree_bound(self) -> int:
        return self.context.r * (self.context.m - 1)

    @property
    def actual_degree(self) -> int:
        return max((len(p) - 1 for row in self.coefficients for p in row), default=-1)

    @property
    def is_identity(self) -> bool:
        return all(not self.coefficients[i][j]
                   for i in range(self.context.m) for j in range(i + 1, self.context.m))

    def evaluate(self, t: int) -> Matrix:
        ctx = self.context
        ctx.stats.tag_evaluations += 1
        t = ctx.normalize(t)
        def evaluate_poly(p: Polynomial) -> int:
            value = 0
            for c in reversed(p):
                value = ctx.normalize(value * t + c)
            return value
        return tuple(tuple(evaluate_poly(p) for p in row) for row in self.coefficients)

    def compose(self, after: Gauge) -> Gauge:
        """Return self*after: apply self's chain action, then after's action."""
        if self.context is not after.context:
            raise ValueError("gauges must use the same Context object")
        ctx = self.context
        ctx.stats.tag_compositions += 1
        if self.is_identity:
            return after
        if after.is_identity:
            return self
        m = ctx.m
        out = [[ctx._poly((1,)) if i == j else () for j in range(m)] for i in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                value = ctx._padd(self.coefficients[i][j], after.coefficients[i][j])
                for k in range(i + 1, j):
                    value = ctx._padd(value, ctx._pmul(self.coefficients[i][k],
                                                      after.coefficients[k][j]))
                out[i][j] = value
        return Gauge(ctx, tuple(tuple(row) for row in out))

    def shift(self, offset: int) -> Gauge:
        """Return the polynomial frame t -> self(t+offset)."""
        ctx = self.context
        ctx.stats.tag_shifts += 1
        offset = ctx.normalize(offset)
        if offset == 0 or self.is_identity:
            return self
        def shift_poly(p: Polynomial) -> Polynomial:
            # Horner substitution in the polynomial ring: out*(t+offset)+c.
            # This uses O(deg(p)^2) ring operations, with no division,
            # binomial-coefficient construction, or repeated powering.
            out: Polynomial = ()
            for c in reversed(p):
                extended = [0] * (len(out) + 1)
                for k, coefficient in enumerate(out):
                    extended[k] += coefficient * offset
                    extended[k + 1] += coefficient
                extended[0] += c
                out = ctx._poly(extended)
            return out
        return Gauge(ctx, tuple(tuple(shift_poly(p) for p in row)
                                for row in self.coefficients))

    def inverse(self) -> Gauge:
        """Polynomial inverse in the same degree-bounded family, without division."""
        ctx = self.context
        ctx.stats.tag_inversions += 1
        if self.is_identity:
            return self
        m = ctx.m
        out = [[ctx._poly((1,)) if i == j else () for j in range(m)] for i in range(m)]
        for gap in range(1, m):
            for i in range(m - gap):
                j = i + gap
                value = self.coefficients[i][j]
                for k in range(i + 1, j):
                    value = ctx._padd(value, ctx._pmul(self.coefficients[i][k], out[k][j]))
                out[i][j] = ctx._pneg(value)
        return Gauge(ctx, tuple(tuple(row) for row in out))


@dataclass(frozen=True, slots=True)
class _Node:
    length: int
    height: int
    product: Matrix
    left: _Node | None = None
    right: _Node | None = None
    lazy: Gauge | None = None


def _height(node: _Node | None) -> int:
    return 0 if node is None else node.height


def _leaf(ctx: Context, value: Matrix) -> _Node:
    ctx.stats.allocations += 1
    return _Node(1, 1, value)


def _branch(ctx: Context, left: _Node, right: _Node) -> _Node:
    ctx.stats.allocations += 1
    return _Node(left.length + right.length, 1 + max(left.height, right.height),
                 ctx.multiply(left.product, right.product), left, right)


def _combine_tags(first: Gauge | None, after: Gauge | None) -> Gauge | None:
    if first is None:
        return after
    if after is None:
        return first
    result = first.compose(after)
    return None if result.is_identity else result


def _shift_tag(tag: Gauge | None, offset: int) -> Gauge | None:
    return None if tag is None else tag.shift(offset)


def _gauged_product(ctx: Context, product: Matrix, length: int,
                    tag: Gauge | None) -> Matrix:
    if tag is None or tag.is_identity:
        return product
    at_start = tag.evaluate(0)
    at_end = tag.evaluate(length)
    return ctx.multiply(ctx.multiply(ctx.inverse_unitriangular(at_start), product), at_end)


def _apply(ctx: Context, node: _Node | None, tag: Gauge | None) -> _Node | None:
    if node is None or tag is None or tag.is_identity:
        return node
    ctx.stats.tag_applications += 1
    ctx.stats.allocations += 1
    product = _gauged_product(ctx, node.product, node.length, tag)
    if node.left is None:
        return _Node(1, 1, product)
    return _Node(node.length, node.height, product, node.left, node.right,
                 _combine_tags(node.lazy, tag))


def _children(ctx: Context, node: _Node) -> tuple[_Node, _Node]:
    """Expose effective children, path-copying at most two lazily acted roots."""
    assert node.left is not None and node.right is not None
    if node.lazy is None:
        return node.left, node.right
    left = _apply(ctx, node.left, node.lazy)
    right = _apply(ctx, node.right, _shift_tag(node.lazy, node.left.length))
    assert left is not None and right is not None
    return left, right


def _balance(ctx: Context, left: _Node, right: _Node) -> _Node:
    if left.height > right.height + 1:
        ll, lr = _children(ctx, left)
        if ll.height >= lr.height:
            return _branch(ctx, ll, _branch(ctx, lr, right))
        lrl, lrr = _children(ctx, lr)
        return _branch(ctx, _branch(ctx, ll, lrl), _branch(ctx, lrr, right))
    if right.height > left.height + 1:
        rl, rr = _children(ctx, right)
        if rr.height >= rl.height:
            return _branch(ctx, _branch(ctx, left, rl), rr)
        rll, rlr = _children(ctx, rl)
        return _branch(ctx, _branch(ctx, left, rll), _branch(ctx, rlr, rr))
    return _branch(ctx, left, right)


def _join(ctx: Context, left: _Node | None, right: _Node | None) -> _Node | None:
    ctx.stats.node_visits += 1
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        ll, lr = _children(ctx, left)
        joined = _join(ctx, lr, right)
        assert joined is not None
        return _balance(ctx, ll, joined)
    if right.height > left.height + 1:
        rl, rr = _children(ctx, right)
        joined = _join(ctx, left, rl)
        assert joined is not None
        return _balance(ctx, joined, rr)
    return _branch(ctx, left, right)


def _split(ctx: Context, node: _Node | None, position: int
           ) -> tuple[_Node | None, _Node | None]:
    ctx.stats.node_visits += 1
    if node is None:
        assert position == 0
        return None, None
    if position == 0:
        return None, node
    if position == node.length:
        return node, None
    left, right = _children(ctx, node)
    if position < left.length:
        a, b = _split(ctx, left, position)
        return a, _join(ctx, b, right)
    if position == left.length:
        return left, right
    a, b = _split(ctx, right, position - left.length)
    return _join(ctx, left, a), b


def _replace(ctx: Context, node: _Node, index: int, value: Matrix) -> _Node:
    ctx.stats.node_visits += 1
    if node.left is None:
        return _leaf(ctx, value)
    left, right = _children(ctx, node)
    if index < left.length:
        return _branch(ctx, _replace(ctx, left, index, value), right)
    return _branch(ctx, left, _replace(ctx, right, index - left.length, value))


def _range_product(ctx: Context, node: _Node, start: int, end: int,
                   inherited: Gauge | None) -> Matrix:
    ctx.stats.node_visits += 1
    if start == 0 and end == node.length:
        return _gauged_product(ctx, node.product, node.length, inherited)
    assert node.left is not None and node.right is not None
    pending = _combine_tags(node.lazy, inherited)
    middle = node.left.length
    if end <= middle:
        return _range_product(ctx, node.left, start, end, pending)
    right_tag = _shift_tag(pending, middle)
    if start >= middle:
        return _range_product(ctx, node.right, start - middle, end - middle, right_tag)
    a = _range_product(ctx, node.left, start, middle, pending)
    b = _range_product(ctx, node.right, 0, end - middle, right_tag)
    return ctx.multiply(a, b)


def _iterate(ctx: Context, node: _Node | None,
             inherited: Gauge | None) -> Iterator[Matrix]:
    if node is None:
        return
    ctx.stats.node_visits += 1
    if node.left is None:
        yield _gauged_product(ctx, node.product, 1, inherited)
        return
    assert node.right is not None
    pending = _combine_tags(node.lazy, inherited)
    yield from _iterate(ctx, node.left, pending)
    yield from _iterate(ctx, node.right, _shift_tag(pending, node.left.length))


@dataclass(frozen=True, slots=True, eq=False)
class GaugeChain:
    """An immutable version handle; concatenation may share any previous versions."""

    context: Context
    _root: _Node | None = field(default=None, repr=False)

    @classmethod
    def empty(cls, context: Context) -> GaugeChain:
        return cls(context)

    @classmethod
    def from_matrices(cls, context: Context, matrices: Iterable[Iterable[Iterable[int]]]
                      ) -> GaugeChain:
        values = [context.matrix(a) for a in matrices]
        def build(start: int, end: int) -> _Node | None:
            if start == end:
                return None
            if end - start == 1:
                return _leaf(context, values[start])
            middle = (start + end) // 2
            left, right = build(start, middle), build(middle, end)
            assert left is not None and right is not None
            return _branch(context, left, right)
        return cls(context, build(0, len(values)))

    def __len__(self) -> int:
        return 0 if self._root is None else self._root.length

    @property
    def height(self) -> int:
        return _height(self._root)

    @property
    def product(self) -> Matrix:
        return self.context.identity_matrix() if self._root is None else self._root.product

    def _position(self, index: int, allow_end: bool = False) -> None:
        if not isinstance(index, int) or index < 0 or index > len(self) or (
            not allow_end and index == len(self)
        ):
            raise IndexError("position outside this chain")

    def _interval(self, start: int, end: int) -> None:
        self._position(start, True)
        self._position(end, True)
        if start > end:
            raise ValueError("range start must not exceed range end")

    def _gauge_context(self, tag: Gauge) -> None:
        if not isinstance(tag, Gauge) or tag.context is not self.context:
            raise ValueError("the gauge must use this chain's Context object")

    def get(self, index: int) -> Matrix:
        self._position(index)
        assert self._root is not None
        return _range_product(self.context, self._root, index, index + 1, None)

    def __getitem__(self, index: int) -> Matrix:
        return self.get(index)

    def range_product(self, start: int, end: int) -> Matrix:
        """Ordered product on [start,end); query creates no rope nodes."""
        self._interval(start, end)
        if start == end:
            return self.context.identity_matrix()
        assert self._root is not None
        return _range_product(self.context, self._root, start, end, None)

    def gauge(self, tag: Gauge) -> GaugeChain:
        """Apply a frame to all factors, with indices starting at zero."""
        self._gauge_context(tag)
        root = _apply(self.context, self._root, tag)
        return self if root is self._root else GaugeChain(self.context, root)

    def range_gauge(self, start: int, end: int, tag: Gauge) -> GaugeChain:
        """Gauge [start,end) in local coordinates: H(0) acts at start."""
        self._interval(start, end)
        self._gauge_context(tag)
        if start == end or tag.is_identity:
            return self
        if start == 0 and end == len(self):
            return self.gauge(tag)
        left, rest = _split(self.context, self._root, start)
        middle, right = _split(self.context, rest, end - start)
        acted = _apply(self.context, middle, tag)
        return GaugeChain(self.context, _join(self.context,
                          _join(self.context, left, acted), right))

    def split(self, position: int) -> tuple[GaugeChain, GaugeChain]:
        self._position(position, True)
        left, right = _split(self.context, self._root, position)
        return GaugeChain(self.context, left), GaugeChain(self.context, right)

    def concat(self, other: GaugeChain) -> GaugeChain:
        """Confluent concatenation; other may be self or an ancestor/sibling."""
        if not isinstance(other, GaugeChain) or other.context is not self.context:
            raise ValueError("chains must use the same Context object")
        return GaugeChain(self.context, _join(self.context, self._root, other._root))

    def replace(self, index: int, matrix: Iterable[Iterable[int]]) -> GaugeChain:
        self._position(index)
        value = self.context.matrix(matrix)
        assert self._root is not None
        return GaugeChain(self.context, _replace(self.context, self._root, index, value))

    def insert(self, position: int, matrix: Iterable[Iterable[int]]) -> GaugeChain:
        self._position(position, True)
        value = self.context.matrix(matrix)
        left, right = _split(self.context, self._root, position)
        return GaugeChain(self.context, _join(self.context,
                          _join(self.context, left, _leaf(self.context, value)), right))

    def delete(self, index: int) -> GaugeChain:
        self._position(index)
        left, rest = _split(self.context, self._root, index)
        _, right = _split(self.context, rest, 1)
        return GaugeChain(self.context, _join(self.context, left, right))

    def to_list(self) -> list[Matrix]:
        return list(self)

    def __iter__(self) -> Iterator[Matrix]:
        return _iterate(self.context, self._root, None)

    def storage_stats(self) -> dict[str, int]:
        """Count reachable physical nodes once, so self-concatenation stays compact."""
        seen: set[int] = set()
        pending = [] if self._root is None else [self._root]
        lazy_tags = max_tag_coefficients = 0
        max_tag_degree = -1
        while pending:
            node = pending.pop()
            if id(node) in seen:
                continue
            seen.add(id(node))
            if node.lazy is not None:
                lazy_tags += 1
                max_tag_coefficients = max(max_tag_coefficients, node.lazy.coefficient_count)
                max_tag_degree = max(max_tag_degree, node.lazy.actual_degree)
            if node.left is not None:
                pending.append(node.left)
            if node.right is not None:
                pending.append(node.right)
        return {"length": len(self), "height": self.height, "unique_nodes": len(seen),
                "lazy_tags": lazy_tags, "max_tag_coefficients": max_tag_coefficients,
                "max_tag_degree": max_tag_degree}

    def validate(self) -> dict[str, int]:
        """Check AVL, cached products, local gauge, and DAG invariants exactly.

        Validation traverses physical nodes, performs algebra, and changes
        instrumentation counters.  Snapshot/reset counters outside validation
        when measuring an operation.
        """
        ctx = self.context
        seen: set[int] = set()
        active: set[int] = set()
        def check(node: _Node | None) -> None:
            if node is None or id(node) in seen:
                return
            assert id(node) not in active, "cycle in immutable rope graph"
            active.add(id(node))
            assert node.product == ctx.matrix(node.product), "non-normalized cached matrix"
            if node.left is None:
                assert node.right is None and node.lazy is None
                assert node.length == node.height == 1
            else:
                assert node.right is not None
                check(node.left)
                check(node.right)
                assert abs(node.left.height - node.right.height) <= 1, "AVL imbalance"
                assert node.height == 1 + max(node.left.height, node.right.height)
                assert node.length == node.left.length + node.right.length
                if node.lazy is not None:
                    assert node.lazy.context is ctx
                    assert node.lazy.coefficient_count <= ctx.tag_capacity
                    assert node.lazy.actual_degree <= node.lazy.degree_bound
                expected = _gauged_product(ctx, ctx.multiply(node.left.product, node.right.product),
                                            node.length, node.lazy)
                assert node.product == expected, "incorrect cached ordered product"
            active.remove(id(node))
            seen.add(id(node))
        check(self._root)
        return self.storage_stats()


__all__ = ["Context", "Gauge", "GaugeChain", "Matrix", "Polynomial", "Stats"]
