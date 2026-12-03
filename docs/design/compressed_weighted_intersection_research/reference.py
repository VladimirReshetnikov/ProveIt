"""Correctness prototype for the fork-safe compressed weighted-intersection index.

The resumable backend deliberately uses ordinary dense dot products. Its work
counter measures elementary multiply-add steps, NOT the AF-F14 fast kernel.
Python integers are exact; this is not a word-RAM performance implementation.
The version records and AVL maps are immutable; only deterministic build jobs
are internally memoized. Sequential use only.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Iterator, Optional, Sequence


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    val: int
    left: Optional[Node]
    right: Optional[Node]
    height: int
    size: int


Root = Optional[Node]


def height(x: Root) -> int:
    return x.height if x else 0


def size(x: Root) -> int:
    return x.size if x else 0


def node(k: int, v: int, l: Root = None, r: Root = None) -> Node:
    return Node(k, v, l, r, 1 + max(height(l), height(r)), 1 + size(l) + size(r))


def rot_left(x: Node) -> Node:
    y = x.right
    assert y is not None
    return node(y.key, y.val, node(x.key, x.val, x.left, y.left), y.right)


def rot_right(x: Node) -> Node:
    y = x.left
    assert y is not None
    return node(y.key, y.val, y.left, node(x.key, x.val, y.right, x.right))


def balance(k: int, v: int, l: Root, r: Root) -> Node:
    if height(l) > height(r) + 1:
        assert l is not None
        if height(l.right) > height(l.left):
            l = rot_left(l)
        return rot_right(node(k, v, l, r))
    if height(r) > height(l) + 1:
        assert r is not None
        if height(r.left) > height(r.right):
            r = rot_right(r)
        return rot_left(node(k, v, l, r))
    return node(k, v, l, r)


def get(x: Root, k: int) -> int:
    while x is not None:
        if k == x.key:
            return x.val
        x = x.left if k < x.key else x.right
    return 0


def pop_min(x: Node) -> tuple[int, int, Root]:
    if x.left is None:
        return x.key, x.val, x.right
    k, v, l = pop_min(x.left)
    return k, v, balance(x.key, x.val, l, x.right)


def put(x: Root, k: int, v: int) -> Root:
    """Set to v; zero means absent. An unchanged write preserves root identity."""
    if x is None:
        return node(k, v) if v != 0 else None
    if k < x.key:
        l = put(x.left, k, v)
        return x if l is x.left else balance(x.key, x.val, l, x.right)
    if k > x.key:
        r = put(x.right, k, v)
        return x if r is x.right else balance(x.key, x.val, x.left, r)
    if v == x.val:
        return x
    if v != 0:
        return node(k, v, x.left, x.right)
    if x.left is None:
        return x.right
    if x.right is None:
        return x.left
    j, z, r = pop_min(x.right)
    return balance(j, z, x.left, r)


def add(x: Root, k: int, delta: int) -> Root:
    return put(x, k, get(x, k) + delta)


def items(x: Root) -> Iterator[tuple[int, int]]:
    stack: list[Node] = []
    while x is not None or stack:
        while x is not None:
            stack.append(x)
            x = x.left
        x = stack.pop()
        yield x.key, x.val
        x = x.right


def from_values(values: Sequence[int]) -> Root:
    pairs = [(k, x) for k, x in enumerate(values) if x]
    def make(a: int, b: int) -> Root:
        if a == b:
            return None
        m = (a + b) // 2
        k, v = pairs[m]
        return node(k, v, make(a, m), make(m + 1, b))
    return make(0, len(pairs))


class DenseJob:
    """A resumable deterministic build: one multiply-add per logical step.

    No dense allocation at construction. Partial output is not queryable.
    All descendants of an epoch-start version may advance this same object.
    Once finished, its output is read-only (by convention of this module).
    """
    __slots__ = ('owner', 'snapshot', 'done_steps', 'total_steps', '_out', '_acc')

    def __init__(self, owner: Index, snapshot: Root):
        self.owner = owner
        self.snapshot = snapshot
        self.done_steps = 0
        self.total_steps = owner.n * owner.n * owner.d
        self._out: list[int] = []
        self._acc = 0

    @property
    def ready(self) -> bool:
        return self.done_steps == self.total_steps

    def advance(self, budget: int) -> int:
        count = min(budget, self.total_steps - self.done_steps)
        n, d = self.owner.n, self.owner.d
        for _ in range(count):
            pair, k = divmod(self.done_steps, d)
            i, j = divmod(pair, n)
            self._acc += self.owner.x[i][k] * get(self.snapshot, k) * self.owner.y[k][j]
            self.done_steps += 1
            if k == d - 1:
                self._out.append(self._acc)
                self._acc = 0
        return count

    def query(self, i: int, j: int) -> int:
        assert self.ready, 'partial build cannot answer a query'
        return self._out[i * self.owner.n + j]


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    owner: Index
    weights: Root
    base: DenseJob
    active: DenseJob
    since_base: Root
    recent: Root
    phase: int


class Index:
    """Fork-safe scheduler and sparse exact corrections; backend is a mock."""
    def __init__(self, x: Sequence[Sequence[int]], y: Sequence[Sequence[int]],
                 w: Sequence[int], epoch: int):
        self.x = tuple(tuple(r) for r in x)
        self.y = tuple(tuple(r) for r in y)
        self.n, self.d = len(self.x), len(w)
        if self.n < 1 or self.d < 1 or any(len(r) != self.d for r in self.x):
            raise ValueError('X has wrong shape')
        if len(self.y) != self.d or any(len(r) != self.n for r in self.y):
            raise ValueError('Y has wrong shape')
        if not 1 <= epoch <= self.d:
            raise ValueError('epoch must lie in [1,D]')
        if any(type(a) is not int for row in (*self.x, *self.y) for a in row):
            raise TypeError('integer matrices required')
        self.epoch = epoch
        self.budget = (self.n * self.n * self.d + epoch - 1) // epoch
        self.work = 0
        self.jobs_created = 0
        self.root = self.replace(w)

    def _new_job(self, weights: Root) -> DenseJob:
        self.jobs_created += 1
        return DenseJob(self, weights)

    def _check(self, v: Version) -> None:
        if v.owner is not self:
            raise ValueError('foreign version')

    def _pair(self, i: int, j: int) -> None:
        if not (0 <= i < self.n and 0 <= j < self.n):
            raise IndexError('pair index out of range')

    def replace(self, w: Sequence[int]) -> Version:
        """Independent ready snapshot on the same immutable X,Y; O(build) work."""
        if len(w) != self.d or any(type(a) is not int for a in w):
            raise ValueError('integer vector of length D required')
        weights = from_values(w)
        base = self._new_job(weights)
        self.work += base.advance(base.total_steps)
        return Version(self, weights, base, base, None, None, 0)

    def fork(self, v: Version) -> Version:
        self._check(v)
        return v

    def update(self, v: Version, k: int, value: int) -> Version:
        self._check(v)
        if not 0 <= k < self.d:
            raise IndexError('coordinate out of range')
        if type(value) is not int:
            raise TypeError('integer weight required')
        old = get(v.weights, k)
        if value == old:
            return v
        change = value - old
        weights = put(v.weights, k, value)
        recent = add(v.recent, k, change)
        since_base = add(v.since_base, k, change)
        # Shared cache advancement is safe: active.snapshot is frozen.
        self.work += v.active.advance(self.budget)
        phase = v.phase + 1
        if phase == self.epoch:
            assert v.active.ready
            # The old active job's snapshot is exactly the start of this epoch.
            # recent is the exact difference between it and the child weights.
            return Version(self, weights, v.active, self._new_job(weights), recent, None, 0)
        return Version(self, weights, v.base, v.active, since_base, recent, phase)

    def _choices(self, v: Version) -> list[tuple[DenseJob, Root]]:
        ans = [(v.base, v.since_base)]
        if v.active.ready and v.active is not v.base:
            ans.append((v.active, v.recent))
        return ans

    def _correction(self, changes: Root, i: int, j: int) -> int:
        return sum(self.x[i][k] * z * self.y[k][j] for k, z in items(changes))

    def query(self, v: Version, i: int, j: int) -> int:
        self._check(v)
        self._pair(i, j)
        base, changes = min(self._choices(v), key=lambda p: size(p[1]))
        return base.query(i, j) + self._correction(changes, i, j)

    def difference(self, u: Version, v: Version, i: int, j: int) -> int:
        """F_v(i,j)-F_u(i,j). Cancel a common ready base if available."""
        self._check(u)
        self._check(v)
        self._pair(i, j)
        if u is v:
            return 0
        common = [(a, b) for x, a in self._choices(u) for y, b in self._choices(v) if x is y]
        if common:
            a, b = min(common, key=lambda p: size(p[0]) + size(p[1]))
            return self._correction(b, i, j) - self._correction(a, i, j)
        return self.query(v, i, j) - self.query(u, i, j)
