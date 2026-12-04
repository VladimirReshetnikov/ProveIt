"""Exact residual sampling from normalized probabilistic decision DAGs.

Bounds count exact rational arithmetic operations; Python integer bit costs
are additional. Canonicalization uses exact dictionary keys. Constant
expected lookup time is a dictionary-model assumption, not a consequence
of exact keys or a worst-case guarantee for Python's dict. Compilation
and sampling never enumerate coordinates. Dense expansion is only in tests.
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass, field
from fractions import Fraction
import random
from typing import Optional


ZERO = Fraction(0)
ONE = Fraction(1)


def _nonnegative(x) -> Fraction:
    q = Fraction(x)
    if q < 0:
        raise ValueError("weights and update factors must be nonnegative")
    return q


def _coin(p: Fraction, rng: random.Random) -> bool:
    """An exact rational Bernoulli trial, not a floating-point comparison."""
    if p <= 0:
        return False
    if p >= 1:
        return True
    return rng.randrange(p.denominator) < p.numerator


@dataclass(frozen=True)
class Node:
    height: int
    p_left: Fraction
    left: Optional[int]
    right: Optional[int]


@dataclass(frozen=True)
class Weight:
    arena: "Arena" = field(repr=False)
    core: Optional[int]
    height: int
    total: Fraction

    @property
    def length(self) -> int:
        return 1 << self.height


class Arena:
    """An append-only canonical arena; every published node is immutable."""

    def __init__(self):
        self.nodes = [Node(0, ONE, None, None)]
        self._unique = {}

    def _check(self, w: Weight):
        if w.arena is not self:
            raise ValueError("handle belongs to another arena")

    def leaf(self, value=1) -> Weight:
        value = _nonnegative(value)
        return Weight(self, 0 if value else None, 0, value)

    def zero(self, height: int) -> Weight:
        if height < 0:
            raise ValueError("negative height")
        return Weight(self, None, height, ZERO)

    def join(self, left: Weight, right: Weight) -> Weight:
        self._check(left)
        self._check(right)
        if left.height != right.height:
            raise ValueError("children must have equal heights")
        height, total = left.height + 1, left.total + right.total
        if not total:
            return self.zero(height)
        p = left.total / total
        key = (height, p, left.core, right.core)
        core = self._unique.get(key)
        if core is None:
            core = len(self.nodes)
            self.nodes.append(Node(*key))
            self._unique[key] = core
        return Weight(self, core, height, total)

    def build(self, values) -> Weight:
        values = list(values)
        n = len(values)
        if n == 0 or n & (n - 1):
            raise ValueError("array length must be a positive power of two")
        row = [self.leaf(value) for value in values]
        while len(row) > 1:
            row = [self.join(row[i], row[i + 1])
                   for i in range(0, len(row), 2)]
        return row[0]

    def uniform(self, height: int, value=1) -> Weight:
        return self.repeat(self.leaf(value), height)

    def repeat(self, w: Weight, levels: int) -> Weight:
        self._check(w)
        if levels < 0:
            raise ValueError("negative repetition level")
        for _ in range(levels):
            w = self.join(w, w)
        return w

    def _children(self, w: Weight):
        if w.height == 0:
            raise ValueError("leaf has no children")
        if w.core is None:
            z = self.zero(w.height - 1)
            return z, z
        node = self.nodes[w.core]
        left_mass = w.total * node.p_left
        return (Weight(self, node.left, w.height - 1, left_mass),
                Weight(self, node.right, w.height - 1,
                       w.total - left_mass))

    def scale(self, w: Weight, factor) -> Weight:
        self._check(w)
        factor = _nonnegative(factor)
        if not factor:
            return self.zero(w.height)
        if factor == 1:
            return w
        return Weight(self, w.core, w.height, w.total * factor)

    def _interval(self, w: Weight, lo: int, hi: int):
        self._check(w)
        if not 0 <= lo <= hi <= w.length:
            raise IndexError("invalid half-open interval")

    def scale_range(self, w: Weight, lo: int, hi: int, factor) -> Weight:
        self._interval(w, lo, hi)
        factor = _nonnegative(factor)
        if lo == hi or factor == 1 or not w.total:
            return w

        def rec(v, start):
            end = start + v.length
            if hi <= start or end <= lo:
                return v
            if lo <= start and end <= hi:
                return self.scale(v, factor)
            left, right = self._children(v)
            mid = start + left.length
            return self.join(rec(left, start), rec(right, mid))

        return rec(w, 0)

    def assign(self, w: Weight, index: int, value) -> Weight:
        self._check(w)
        if not 0 <= index < w.length:
            raise IndexError("coordinate out of bounds")
        value = _nonnegative(value)

        def rec(v, i):
            if not v.height:
                return v if v.total == value else self.leaf(value)
            left, right = self._children(v)
            if i < left.length:
                return self.join(rec(left, i), right)
            return self.join(left, rec(right, i - left.length))

        return rec(w, index)

    def range_mass(self, w: Weight, lo: int, hi: int) -> Fraction:
        self._interval(w, lo, hi)

        def rec(v, start):
            end = start + v.length
            if hi <= start or end <= lo or not v.total:
                return ZERO
            if lo <= start and end <= hi:
                return v.total
            left, right = self._children(v)
            return rec(left, start) + rec(right, start + left.length)

        return rec(w, 0)

    def get(self, w: Weight, index: int) -> Fraction:
        return self.range_mass(w, index, index + 1)


class AliasTable:
    """Exact Walker/Vose table over a finite list of positive weights."""

    def __init__(self, weights):
        weights = [Fraction(x) for x in weights]
        if not weights or any(x <= 0 for x in weights):
            raise ValueError("alias weights must be positive")
        n, total = len(weights), sum(weights, ZERO)
        scaled = [x * n / total for x in weights]
        small = [i for i, x in enumerate(scaled) if x < 1]
        large = [i for i, x in enumerate(scaled) if x >= 1]
        self.prob = [ONE] * n
        self.alias = list(range(n))
        while small and large:
            i, j = small.pop(), large.pop()
            self.prob[i], self.alias[i] = scaled[i], j
            scaled[j] -= 1 - scaled[i]
            (small if scaled[j] < 1 else large).append(j)

    def sample(self, rng) -> int:
        i = rng.randrange(len(self.prob))
        return i if _coin(self.prob[i], rng) else self.alias[i]


@dataclass(frozen=True)
class Edge:
    parent: int
    child: int
    bit: int
    probability: Fraction


@dataclass
class State:
    u: Optional[int]
    v: Optional[int]
    lam: Fraction
    height: int
    terminal_core: Optional[int]
    terminal: bool
    outgoing: list = field(default_factory=list)
    incoming: list = field(default_factory=list)
    flow: Fraction = ZERO
    reverse_alias: Optional[AliasTable] = None


@dataclass(frozen=True)
class Terminal:
    state: int
    lam: Fraction
    p: Fraction
    q: Fraction


class LikelihoodIndex:
    """Compile P,Q once; sample max(P-t*Q,0)/H(t) for any rational t>=0."""

    def __init__(self, p: Weight, q: Weight):
        if p.arena is not q.arena or p.height != q.height:
            raise ValueError("inputs need the same arena and coordinate height")
        if not p.total or not q.total:
            raise ValueError("both input distributions must have positive mass")
        self.arena, self.height = p.arena, p.height
        self.states, self.edges, self._unique, self._postorder = [], [], {}, []
        self.root = self._state(p.core, q.core, Fraction(1, 2), p.height)
        self.states[self.root].flow = ONE
        for sid in reversed(self._postorder):
            state = self.states[sid]
            for eid in state.outgoing:
                e = self.edges[eid]
                self.states[e.child].flow += state.flow * e.probability
        terminals = []
        for sid, state in enumerate(self.states):
            if state.incoming:
                weights = [self.states[self.edges[e].parent].flow *
                           self.edges[e].probability for e in state.incoming]
                assert sum(weights, ZERO) == state.flow
                state.reverse_alias = AliasTable(weights)
            if state.terminal:
                terminals.append(Terminal(sid, state.lam,
                                          2 * state.flow * state.lam,
                                          2 * state.flow * (1 - state.lam)))
        self.terminals = sorted(terminals, key=lambda x: x.lam)
        self._lam = [x.lam for x in self.terminals]
        self._prefix_p, self._prefix_q = [ZERO], [ZERO]
        for terminal in self.terminals:
            self._prefix_p.append(self._prefix_p[-1] + terminal.p)
            self._prefix_q.append(self._prefix_q[-1] + terminal.q)
        assert self._prefix_p[-1] == self._prefix_q[-1] == 1
        self.last_sample = {}
        fractions = [s.lam for s in self.states] + [s.flow for s in self.states]
        fractions += [e.probability for e in self.edges]
        fractions += self._prefix_p + self._prefix_q
        fractions += [x for s in self.states if s.reverse_alias
                      for x in s.reverse_alias.prob]
        self.stats = {
            "states": len(self.states), "edges": len(self.edges),
            "terminals": len(self.terminals), "height": self.height,
            "max_indegree": max(len(s.incoming) for s in self.states),
            "max_fraction_bits": max(max(x.numerator.bit_length(),
                                         x.denominator.bit_length())
                                     for x in fractions),
        }

    def _branch(self, core, bit):
        if core is None:
            return ZERO, None
        node = self.arena.nodes[core]
        return ((node.p_left, node.left) if bit == 0 else
                (1 - node.p_left, node.right))

    def _state(self, u, v, lam, height):
        if lam == 0:
            u = None
        if lam == 1:
            v = None
        key = (u, v, lam, height)
        if key in self._unique:
            return self._unique[key]
        terminal = lam in (0, 1) or u == v
        active_core = v if lam == 0 else u
        sid = len(self.states)
        self._unique[key] = sid
        self.states.append(State(u, v, lam, height,
                                 active_core if terminal else None, terminal))
        if terminal:
            assert active_core is not None
            self._postorder.append(sid)
            return sid
        assert height > 0
        for bit in (0, 1):
            pb, uc = self._branch(u, bit)
            qb, vc = self._branch(v, bit)
            z = lam * pb + (1 - lam) * qb
            if z:
                child = self._state(uc, vc, lam * pb / z, height - 1)
                eid = len(self.edges)
                self.edges.append(Edge(sid, child, bit, z))
                self.states[sid].outgoing.append(eid)
                self.states[child].incoming.append(eid)
        self._postorder.append(sid)
        return sid

    def _threshold(self, t):
        t = _nonnegative(t)
        return t, bisect_right(self._lam, t / (1 + t))

    def _mass(self, lo, hi, t):
        return (self._prefix_p[hi] - self._prefix_p[lo] -
                t * (self._prefix_q[hi] - self._prefix_q[lo]))

    def h(self, t=1) -> Fraction:
        t, cutoff = self._threshold(t)
        return self._mass(cutoff, len(self.terminals), t)

    def sample(self, t=1, rng=None) -> int:
        """One exact residual draw; raises ValueError if H(t)=0.

        Uses O(log T + height) exact random/arithmetic primitives, where T
        is the terminal-state count. Random-bit costs are not unit costs.
        """
        if rng is None:
            rng = random.SystemRandom()
        t, cutoff = self._threshold(t)
        lo, hi = 0, len(self.terminals)
        mass = self._mass(cutoff, hi, t)
        if not mass:
            raise ValueError("the positive residual has zero total mass")
        selection_steps = 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            left_mass = (self._mass(max(lo, cutoff), mid, t)
                         if mid > cutoff else ZERO)
            if _coin(left_mass / mass, rng):
                hi, mass = mid, left_mass
            else:
                lo, mass = mid, mass - left_mass
            selection_steps += 1
        terminal = self.terminals[lo]
        sid = terminal.state
        reversed_bits = []
        while sid != self.root:
            state = self.states[sid]
            eid = state.incoming[state.reverse_alias.sample(rng)]
            edge = self.edges[eid]
            reversed_bits.append(edge.bit)
            sid = edge.parent
        coordinate = 0
        for bit in reversed(reversed_bits):
            coordinate = coordinate * 2 + bit
        state = self.states[terminal.state]
        core = state.terminal_core
        suffix_steps = 0
        while self.arena.nodes[core].height:
            node = self.arena.nodes[core]
            bit = 0 if _coin(node.p_left, rng) else 1
            coordinate = coordinate * 2 + bit
            core = node.left if bit == 0 else node.right
            suffix_steps += 1
        assert len(reversed_bits) + suffix_steps == self.height
        self.last_sample = {"terminal_steps": selection_steps,
                            "backwards_steps": len(reversed_bits),
                            "suffix_steps": suffix_steps}
        return coordinate
