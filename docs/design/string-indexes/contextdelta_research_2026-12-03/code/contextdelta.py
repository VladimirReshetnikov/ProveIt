"""ContextDelta: exact persistent comparisons of finite-state outputs.

The input is a fixed-length word over integer tokens 0,...,alphabet_size-1.
A deterministic Mealy machine emits one finite-alphabet output per token.
This implementation stores exact source-content identities, transition maps,
and all same-source, different-context output Hamming distances at each node.

Hash consing uses Python tuple/integer dictionary keys. Hash collisions cannot
produce a false equality, since the dictionary compares keys exactly. Its
expected lookup time is a separate assumption from semantic exactness.

All versions in a comparison must belong to the same arena and have the same
length. There is no mutation of an existing node or version. The arena keeps
all interned nodes alive; garbage collection is deliberately outside this
reference implementation.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Hashable, Iterable, Iterator, Sequence


@dataclass(frozen=True, slots=True)
class MealyMachine:
    """Tables are indexed [state][token]; output precedes the state update."""

    transitions: tuple[tuple[int, ...], ...]
    outputs: tuple[tuple[Hashable, ...], ...]

    def __post_init__(self) -> None:
        transitions = tuple(tuple(row) for row in self.transitions)
        outputs = tuple(tuple(row) for row in self.outputs)
        object.__setattr__(self, "transitions", transitions)
        object.__setattr__(self, "outputs", outputs)
        if not transitions or not transitions[0]:
            raise ValueError("at least one state and one input token are required")
        states, alphabet = len(transitions), len(transitions[0])
        if len(outputs) != states:
            raise ValueError("transition and output tables need the same states")
        if any(len(row) != alphabet for row in transitions + outputs):
            raise ValueError("all machine rows need the same alphabet")
        if any(not isinstance(q, int) or q < 0 or q >= states
               for row in transitions for q in row):
            raise ValueError("a transition names an invalid state")

    @property
    def state_count(self) -> int:
        return len(self.transitions)

    @property
    def alphabet_size(self) -> int:
        return len(self.transitions[0])


@dataclass(frozen=True, slots=True)
class _Node:
    length: int
    transitions: tuple[int, ...]
    disagreements: tuple[int, ...]
    left: int = -1
    right: int = -1
    token: int = -1


@dataclass(frozen=True, slots=True)
class Version:
    arena: "ContextArena"
    root: int

    def __post_init__(self) -> None:
        if not isinstance(self.arena, ContextArena):
            raise ValueError("a version requires a ContextArena")
        self.arena._check_version(self)

    @property
    def length(self) -> int:
        self.arena._check_version(self)
        return self.arena._nodes[self.root].length


@dataclass(slots=True)
class PrepareStats:
    pair_visits: int = 0
    equal_blocks: int = 0
    unequal_leaves: int = 0
    view_nodes: int = 0

    def as_dict(self) -> dict[str, int]:
        return {"pair_visits": self.pair_visits,
                "equal_blocks": self.equal_blocks,
                "unequal_leaves": self.unequal_leaves,
                "view_nodes": self.view_nodes}


@dataclass(slots=True)
class QueryStats:
    node_visits: int = 0


@dataclass(frozen=True, slots=True)
class _View:
    """A branch, an equal-source block, or an unequal-source leaf.

    node >= 0 denotes an equal-source block with incoming states p and q.
    A branch has left/right. An unequal-source leaf has neither, node=-1.
    """

    length: int
    count: int
    node: int = -1
    p: int = 0
    q: int = 0
    left: "_View | None" = None
    right: "_View | None" = None


class ContextArena:
    def __init__(self, machine: MealyMachine):
        self._machine = machine
        s = machine.state_count
        self._nodes: list[_Node] = [
            _Node(0, tuple(range(s)), (0,) * (s * s))
        ]
        self._leaves: dict[int, int] = {}
        self._branches: dict[tuple[int, int], int] = {}
        self._intern_hits = 0
        self._compositions = 0

    @property
    def machine(self) -> MealyMachine:
        """The fixed machine is a read-only arena policy."""
        return self._machine

    def _check_token(self, token: int) -> None:
        if not isinstance(token, int) or not 0 <= token < self.machine.alphabet_size:
            raise ValueError("input token is outside the machine alphabet")

    def _check_state(self, state: int) -> None:
        if not isinstance(state, int) or not 0 <= state < self.machine.state_count:
            raise ValueError("initial state is outside the machine state set")

    def _check_version(self, version: Version) -> None:
        if not isinstance(version, Version):
            raise ValueError("expected a Version handle")
        if version.arena is not self:
            raise ValueError("versions must belong to this arena")
        if type(version.root) is not int or not 0 <= version.root < len(self._nodes):
            raise ValueError("version root is outside this arena")

    def source_equal(self, left: Version, right: Version) -> bool:
        """Exact constant-time source equality for two handles in this arena."""
        self._check_version(left)
        self._check_version(right)
        return left.root == right.root

    def final_state(self, version: Version, initial_state: int = 0) -> int:
        """Return the final execution state in constant time."""
        self._check_version(version)
        self._check_state(initial_state)
        return self._nodes[version.root].transitions[initial_state]

    def _leaf(self, token: int) -> int:
        present = self._leaves.get(token)
        if present is not None:
            self._intern_hits += 1
            return present
        machine = self.machine
        s = machine.state_count
        transitions = tuple(machine.transitions[p][token] for p in range(s))
        outputs = tuple(machine.outputs[p][token] for p in range(s))
        disagreements = tuple(int(outputs[p] != outputs[q])
                              for p in range(s) for q in range(s))
        result = len(self._nodes)
        self._nodes.append(_Node(1, transitions, disagreements, token=token))
        self._leaves[token] = result
        return result

    def _branch(self, left: int, right: int) -> int:
        key = (left, right)
        present = self._branches.get(key)
        if present is not None:
            self._intern_hits += 1
            return present
        a, b = self._nodes[left], self._nodes[right]
        if a.length == 0 or b.length == 0:
            raise ValueError("internal branches must have two nonempty children")
        s = self.machine.state_count
        transitions = tuple(b.transitions[a.transitions[p]] for p in range(s))
        disagreements = tuple(
            a.disagreements[p * s + q]
            + b.disagreements[a.transitions[p] * s + a.transitions[q]]
            for p in range(s) for q in range(s)
        )
        result = len(self._nodes)
        self._nodes.append(_Node(a.length + b.length, transitions,
                                 disagreements, left, right))
        self._branches[key] = result
        self._compositions += 1
        return result

    def build(self, tokens: Iterable[int]) -> Version:
        """Build with the canonical length-dependent floor-half split shape."""
        word = tuple(tokens)
        for token in word:
            self._check_token(token)

        def rec(lo: int, hi: int) -> int:
            if lo == hi:
                return 0
            if hi - lo == 1:
                return self._leaf(word[lo])
            mid = lo + (hi - lo) // 2
            return self._branch(rec(lo, mid), rec(mid, hi))

        return Version(self, rec(0, len(word)))

    def update(self, version: Version, index: int, token: int) -> Version:
        """Return a point-assigned version; the parent may be any old version."""
        self._check_version(version)
        self._check_token(token)
        if not isinstance(index, int) or not 0 <= index < version.length:
            raise IndexError("source index outside the version")

        def rec(node_id: int, at: int) -> int:
            node = self._nodes[node_id]
            if node.length == 1:
                return self._leaf(token)
            left_size = self._nodes[node.left].length
            if at < left_size:
                return self._branch(rec(node.left, at), node.right)
            return self._branch(node.left, rec(node.right, at - left_size))

        return Version(self, rec(version.root, index))

    def tokens(self, version: Version) -> tuple[int, ...]:
        """Materialize the source for debugging, in linear time."""
        self._check_version(version)

        def rec(node_id: int) -> Iterator[int]:
            node = self._nodes[node_id]
            if node.length == 0:
                return
            if node.length == 1:
                yield node.token
            else:
                yield from rec(node.left)
                yield from rec(node.right)

        return tuple(rec(version.root))

    def allocation_stats(self) -> dict[str, int]:
        s = self.machine.state_count
        nodes = len(self._nodes)
        return {"nodes": nodes,
                "transition_cells": nodes * s,
                "disagreement_cells": nodes * s * s,
                "table_cells": nodes * (s + s * s),
                "intern_hits": self._intern_hits,
                "compositions": self._compositions}

    def prepare(self, left: Version, right: Version, left_state: int = 0,
                right_state: int = 0) -> "Comparison":
        """Compare outputs without enumerating shared source blocks.

        The result retains only a comparison frontier plus references to
        immutable source nodes. Its count is available immediately.
        """
        self._check_version(left)
        self._check_version(right)
        self._check_state(left_state)
        self._check_state(right_state)
        if left.length != right.length:
            raise ValueError("Hamming comparison requires equal source lengths")
        stats = PrepareStats()
        s = self.machine.state_count

        def rec(a_id: int, b_id: int, p: int, q: int) -> tuple[_View, int, int]:
            stats.pair_visits += 1
            stats.view_nodes += 1
            a, b = self._nodes[a_id], self._nodes[b_id]
            if a_id == b_id:
                stats.equal_blocks += 1
                view = _View(a.length, a.disagreements[p * s + q],
                             node=a_id, p=p, q=q)
                return view, a.transitions[p], a.transitions[q]
            if a.length == 1:
                stats.unequal_leaves += 1
                different = int(self.machine.outputs[p][a.token]
                                != self.machine.outputs[q][b.token])
                return (_View(1, different), a.transitions[p], b.transitions[q])
            view_l, p_mid, q_mid = rec(a.left, b.left, p, q)
            view_r, p_end, q_end = rec(a.right, b.right, p_mid, q_mid)
            return (_View(a.length, view_l.count + view_r.count,
                          left=view_l, right=view_r), p_end, q_end)

        view, final_left, final_right = rec(left.root, right.root,
                                           left_state, right_state)
        return Comparison(self, view, stats, final_left, final_right)


@dataclass(frozen=True, slots=True)
class Comparison:
    """An immutable prepared mismatch index.

    The statistics object is observational and intentionally mutable. Editing
    its counters never changes the represented comparison or its queries.
    """

    arena: ContextArena
    _view: _View
    stats: PrepareStats
    final_left_state: int
    final_right_state: int

    @property
    def count(self) -> int:
        return self._view.count

    @property
    def length(self) -> int:
        return self._view.length

    def rank(self, end: int, stats: QueryStats | None = None) -> int:
        """Count disagreements at source positions in [0, end)."""
        if not isinstance(end, int) or not 0 <= end <= self.length:
            raise IndexError("rank endpoint outside [0, length]")
        counter = stats if stats is not None else QueryStats()
        arena, s = self.arena, self.arena.machine.state_count

        def same(node_id: int, p: int, q: int, upto: int) -> int:
            counter.node_visits += 1
            node = arena._nodes[node_id]
            if upto == 0:
                return 0
            if upto == node.length:
                return node.disagreements[p * s + q]
            a = arena._nodes[node.left]
            if upto <= a.length:
                return same(node.left, p, q, upto)
            return (a.disagreements[p * s + q]
                    + same(node.right, a.transitions[p], a.transitions[q],
                           upto - a.length))

        def rec(view: _View, upto: int) -> int:
            counter.node_visits += 1
            if upto == 0:
                return 0
            if upto == view.length:
                return view.count
            if view.node >= 0:
                return same(view.node, view.p, view.q, upto)
            assert view.left is not None and view.right is not None
            if upto <= view.left.length:
                return rec(view.left, upto)
            return view.left.count + rec(view.right, upto - view.left.length)

        return rec(self._view, end)

    def select(self, ordinal: int, stats: QueryStats | None = None) -> int:
        """Return the position of the zero-based ordinal-th disagreement."""
        if not isinstance(ordinal, int) or not 0 <= ordinal < self.count:
            raise IndexError("disagreement ordinal outside [0, count)")
        counter = stats if stats is not None else QueryStats()
        arena, s = self.arena, self.arena.machine.state_count

        def same(node_id: int, p: int, q: int, target: int, offset: int) -> int:
            counter.node_visits += 1
            node = arena._nodes[node_id]
            if node.length == 1:
                return offset
            a = arena._nodes[node.left]
            count_l = a.disagreements[p * s + q]
            if target < count_l:
                return same(node.left, p, q, target, offset)
            return same(node.right, a.transitions[p], a.transitions[q],
                        target - count_l, offset + a.length)

        def rec(view: _View, target: int, offset: int) -> int:
            counter.node_visits += 1
            if view.node >= 0:
                return same(view.node, view.p, view.q, target, offset)
            if view.length == 1:
                return offset
            assert view.left is not None and view.right is not None
            if target < view.left.count:
                return rec(view.left, target, offset)
            return rec(view.right, target - view.left.count,
                       offset + view.left.length)

        return rec(self._view, ordinal, 0)

    def range_count(self, start: int, end: int, stats: QueryStats | None = None) -> int:
        """Count disagreements in the half-open interval [start, end)."""
        if not isinstance(start, int) or not isinstance(end, int) or not 0 <= start <= end <= self.length:
            raise IndexError("range endpoints must satisfy 0 <= start <= end <= length")
        return self.rank(end, stats) - self.rank(start, stats)

    def first(self, stats: QueryStats | None = None) -> int | None:
        """Return the first disagreement, or None when the outputs agree."""
        return self.select(0, stats) if self.count else None

    def runs(self, stats: QueryStats | None = None) -> list[tuple[int, int]]:
        """Return maximal half-open disagreement intervals.

        Whole count-zero and count-equals-length blocks are consumed in one
        step. Expansion is confined to blocks containing a mismatch boundary.
        Adjacent all-disagreement blocks are merged in the output list.
        """
        counter = stats if stats is not None else QueryStats()
        arena, s = self.arena, self.arena.machine.state_count
        intervals: list[tuple[int, int]] = []

        def emit(start: int, end: int) -> None:
            if intervals and intervals[-1][1] == start:
                intervals[-1] = (intervals[-1][0], end)
            else:
                intervals.append((start, end))

        def same(node_id: int, p: int, q: int, offset: int) -> None:
            counter.node_visits += 1
            node = arena._nodes[node_id]
            count = node.disagreements[p * s + q]
            if count == 0:
                return
            if count == node.length:
                emit(offset, offset + node.length)
                return
            a = arena._nodes[node.left]
            same(node.left, p, q, offset)
            same(node.right, a.transitions[p], a.transitions[q], offset + a.length)

        def rec(view: _View, offset: int) -> None:
            counter.node_visits += 1
            if view.count == 0:
                return
            if view.count == view.length:
                emit(offset, offset + view.length)
                return
            if view.node >= 0:
                same(view.node, view.p, view.q, offset)
            else:
                assert view.left is not None and view.right is not None
                rec(view.left, offset)
                rec(view.right, offset + view.left.length)

        rec(self._view, 0)
        return intervals

    def report(self, stats: QueryStats | None = None) -> list[int]:
        """Report every disagreement in increasing order, pruning count-zero nodes."""
        counter = stats if stats is not None else QueryStats()
        arena, s = self.arena, self.arena.machine.state_count
        positions: list[int] = []

        def same(node_id: int, p: int, q: int, offset: int) -> None:
            counter.node_visits += 1
            node = arena._nodes[node_id]
            if node.disagreements[p * s + q] == 0:
                return
            if node.length == 1:
                positions.append(offset)
                return
            a = arena._nodes[node.left]
            same(node.left, p, q, offset)
            same(node.right, a.transitions[p], a.transitions[q], offset + a.length)

        def rec(view: _View, offset: int) -> None:
            counter.node_visits += 1
            if view.count == 0:
                return
            if view.node >= 0:
                same(view.node, view.p, view.q, offset)
            elif view.length == 1:
                positions.append(offset)
            else:
                assert view.left is not None and view.right is not None
                rec(view.left, offset)
                rec(view.right, offset + view.left.length)

        rec(self._view, 0)
        return positions


def quote_machine() -> MealyMachine:
    """0 is ordinary text; 1 toggles context. Output is the entering context."""
    return MealyMachine(((0, 1), (1, 0)), ((0, 0), (1, 1)))
