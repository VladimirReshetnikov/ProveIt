"""ResidualRope: persistent erasing-transducer images over immutable AVL ropes.

This is an original reference implementation, using only the Python standard
library. It implements the construction described by the accompanying paper;
the mathematical action laws are requirements of a supplied family, not facts
that a finite collection of runtime tests can establish for an arbitrary API.

Each ordinary rope node stores only its own token string and scalar summaries:
for every action, the image length and the residual state. It never stores an
image rope or a source view. A finite graph of immutable control records carries
the image roots. A transformation follows one precomputed control edge.

The parity family has an explicit marker singleton MARK. A marker toggles the
parity filters O and H, and is erased by every action except I. Every other token
is a payload and is returned by identity, without an equality or hashing call.

Complexity counts constant-time token operations and integer metadata arithmetic.
Python's unbounded integers, allocation, garbage collection and callback costs
are additional implementation costs. Cyclic control records require tracing GC
or an appropriate cycle-aware owner in another language.
"""

from __future__ import annotations

from dataclasses import dataclass, fields
from enum import IntEnum
from typing import Any, Iterable, Iterator, Protocol


class _Marker:
    __slots__ = ()

    def __repr__(self) -> str:
        return "MARK"


MARK = _Marker()


class Action(IntEnum):
    I = 0
    Z = 1
    A = 2
    O = 3
    H = 4


class FiniteFamily(Protocol):
    """A finite, composition- and residual-closed, nonexpanding family.

    Actions are numbered 0,...,q-1. ``compose(outer, inner)`` means outer after
    inner. ``step(f, token)`` returns (output_tuple, residual_action), where the
    output tuple has length zero or one. For every input token the map from
    f to residual_action must be a permutation. ``identity`` must act as the
    identity on every word; its local step must emit the input token and leave
    the identity residual unchanged. ``names`` supplies q distinct display names.
    All these operations and their returned token references must stay stable.
    """

    names: tuple[str, ...]
    identity: int

    def compose(self, outer: int, inner: int) -> int: ...

    def step(self, action: int, token: Any) -> tuple[tuple[Any, ...], int]: ...


class ParityFamily:
    """I: identity; Z: empty; A: strip markers; O/H: even/odd context data."""

    names = ("I", "Z", "A", "O", "H")
    identity = int(Action.I)
    _composition = (
        (0, 1, 2, 3, 4),
        (1, 1, 1, 1, 1),
        (2, 1, 2, 3, 4),
        (3, 1, 2, 3, 4),
        (4, 1, 1, 1, 1),
    )

    def compose(self, outer: int, inner: int) -> int:
        return self._composition[outer][inner]

    def step(self, action: int, token: Any) -> tuple[tuple[Any, ...], int]:
        if token is MARK:
            if action == Action.I:
                return (token,), action
            if action == Action.O:
                return (), int(Action.H)
            if action == Action.H:
                return (), int(Action.O)
            return (), action
        if action in (Action.I, Action.A, Action.O):
            return (token,), action
        return (), action


PARITY_FAMILY = ParityFamily()


@dataclass(slots=True)
class Stats:
    node_allocations: int = 0
    summary_entries: int = 0
    join_steps: int = 0
    split_steps: int = 0
    get_steps: int = 0
    action_calls: int = 0
    transition_calls: int = 0
    composition_calls: int = 0
    transform_calls: int = 0
    control_records: int = 0
    control_edges: int = 0

    def snapshot(self) -> dict[str, int]:
        return {f.name: getattr(self, f.name) for f in fields(self)}

    def reset(self) -> None:
        for f in fields(self):
            setattr(self, f.name, 0)


@dataclass(frozen=True, slots=True, eq=False)
class _Node:
    left: _Node | None
    right: _Node | None
    token: Any
    size: int
    height: int
    image_lengths: tuple[int, ...]
    residuals: tuple[int, ...]


def _size(node: _Node | None) -> int:
    return 0 if node is None else node.size


def _height(node: _Node | None) -> int:
    return 0 if node is None else node.height


class Arena:
    """Stable action policy and diagnostic counters; retains no rope roots."""

    __slots__ = ("family", "q", "stats", "_names")

    def __init__(self, family: FiniteFamily = PARITY_FAMILY) -> None:
        self.family = family
        self.q = len(family.names)
        if self.q < 1 or len(set(family.names)) != self.q:
            raise ValueError("The family needs at least one distinct action name.")
        if not 0 <= int(family.identity) < self.q:
            raise ValueError("Invalid identity action.")
        self.stats = Stats()
        self._names = {name: i for i, name in enumerate(family.names)}

    def action_id(self, action: int | str) -> int:
        if isinstance(action, str):
            try:
                return self._names[action]
            except KeyError as exc:
                raise ValueError(f"Unknown action {action!r}") from exc
        if not isinstance(action, int) or not 0 <= action < self.q:
            raise ValueError("Action index outside this family.")
        return int(action)

    def _step(self, action: int, token: Any) -> tuple[tuple[Any, ...], int]:
        self.stats.action_calls += 1
        self.stats.transition_calls += 1
        output, residual = self.family.step(action, token)
        if len(output) > 1 or not 0 <= residual < self.q:
            raise ValueError("Family transition is not a valid erasing transition.")
        return output, int(residual)

    def _compose(self, outer: int, inner: int) -> int:
        self.stats.action_calls += 1
        self.stats.composition_calls += 1
        result = self.family.compose(outer, inner)
        if not 0 <= result < self.q:
            raise ValueError("Family composition escaped the finite family.")
        return int(result)

    def _leaf(self, token: Any) -> _Node:
        lengths: list[int] = []
        residuals: list[int] = []
        seen = [False] * self.q
        for f in range(self.q):
            output, residual = self._step(f, token)
            if seen[residual]:
                raise ValueError("A symbol's residual-state map is not a permutation.")
            seen[residual] = True
            lengths.append(len(output))
            residuals.append(residual)
        self.stats.node_allocations += 1
        self.stats.summary_entries += self.q
        return _Node(None, None, token, 1, 1, tuple(lengths), tuple(residuals))

    def _make(self, left: _Node | None, right: _Node | None) -> _Node | None:
        if left is None:
            return right
        if right is None:
            return left
        lengths = tuple(
            left.image_lengths[f] + right.image_lengths[left.residuals[f]]
            for f in range(self.q)
        )
        residuals = tuple(right.residuals[left.residuals[f]] for f in range(self.q))
        self.stats.node_allocations += 1
        self.stats.summary_entries += self.q
        return _Node(left, right, None, left.size + right.size,
                     1 + max(left.height, right.height), lengths, residuals)

    def _balance(self, left: _Node | None, right: _Node | None) -> _Node | None:
        if _height(left) > _height(right) + 1:
            assert left is not None and left.left is not None and left.right is not None
            if _height(left.left) >= _height(left.right):
                return self._make(left.left, self._make(left.right, right))
            middle = left.right
            assert middle.left is not None and middle.right is not None
            return self._make(self._make(left.left, middle.left),
                              self._make(middle.right, right))
        if _height(right) > _height(left) + 1:
            assert right is not None and right.left is not None and right.right is not None
            if _height(right.right) >= _height(right.left):
                return self._make(self._make(left, right.left), right.right)
            middle = right.left
            assert middle.left is not None and middle.right is not None
            return self._make(self._make(left, middle.left),
                              self._make(middle.right, right.right))
        return self._make(left, right)

    def _join(self, left: _Node | None, right: _Node | None) -> _Node | None:
        self.stats.join_steps += 1
        if left is None:
            return right
        if right is None:
            return left
        if left.height > right.height + 1:
            assert left.left is not None and left.right is not None
            return self._balance(left.left, self._join(left.right, right))
        if right.height > left.height + 1:
            assert right.left is not None and right.right is not None
            return self._balance(self._join(left, right.left), right.right)
        return self._make(left, right)

    def _split(self, node: _Node | None, k: int) -> tuple[_Node | None, _Node | None]:
        self.stats.split_steps += 1
        if k == 0:
            return None, node
        if k == _size(node):
            return node, None
        assert node is not None and node.left is not None and node.right is not None
        left_size = node.left.size
        if k == left_size:
            return node.left, node.right
        if k < left_size:
            prefix, middle = self._split(node.left, k)
            return prefix, self._join(middle, node.right)
        middle, suffix = self._split(node.right, k - left_size)
        return self._join(node.left, middle), suffix

    def _build_plain(self, tokens: list[Any], lo: int, hi: int) -> _Node | None:
        if lo == hi:
            return None
        if hi - lo == 1:
            return self._leaf(tokens[lo])
        mid = (lo + hi) // 2
        return self._make(self._build_plain(tokens, lo, mid),
                          self._build_plain(tokens, mid, hi))

    def _views(self, roots: list[_Node | None]) -> ResidualRope:
        """Construct locally, wire, then publish an immutable orbit graph.

        No published record has a backpointer to ``roots`` or ``views``. Once this
        method returns, a transformed view reaches only its composition orbit.
        ``object.__setattr__`` is confined to unpublished initialization here.
        """
        if len(roots) != self.q:
            raise ValueError("An image root is required for every action.")
        views = [ResidualRope(root, (), self) for root in roots]
        for f, view in enumerate(views):
            edges = tuple(views[self._compose(g, f)] for g in range(self.q))
            object.__setattr__(view, "_next", edges)
        self.stats.control_records += self.q
        self.stats.control_edges += self.q * self.q
        return views[self.family.identity]

    def from_tokens(self, tokens: Iterable[Any]) -> ResidualRope:
        data = list(tokens)
        roots: list[_Node | None] = []
        for initial in range(self.q):
            state = initial
            output: list[Any] = []
            for token in data:
                emitted, state = self._step(state, token)
                output.extend(emitted)
            roots.append(self._build_plain(output, 0, len(output)))
        return self._views(roots)


@dataclass(frozen=True, slots=True, eq=False)
class ResidualRope:
    """One immutable view in a finite orbit graph.

    Positions are nonnegative. Ranges use [start, stop). Direct construction is
    an implementation detail; use ``from_tokens`` or ``Arena.from_tokens``.
    """

    _root: _Node | None
    _next: tuple[ResidualRope, ...]
    _arena: Arena

    @classmethod
    def from_tokens(cls, tokens: Iterable[Any], *, arena: Arena | None = None,
                    family: FiniteFamily = PARITY_FAMILY) -> ResidualRope:
        if arena is not None and family is not PARITY_FAMILY and family is not arena.family:
            raise ValueError("Conflicting arena and family arguments.")
        return (Arena(family) if arena is None else arena).from_tokens(tokens)

    @property
    def length(self) -> int:
        return _size(self._root)

    @property
    def height(self) -> int:
        return _height(self._root)

    @property
    def arena(self) -> Arena:
        return self._arena

    def __len__(self) -> int:
        return self.length

    def _boundary(self, k: int) -> None:
        if not isinstance(k, int) or not 0 <= k <= self.length:
            raise IndexError("Position outside rope boundaries.")

    def _range(self, start: int, stop: int) -> None:
        self._boundary(start)
        self._boundary(stop)
        if stop < start:
            raise IndexError("Range stop precedes its start.")

    def _compatible(self, other: ResidualRope) -> None:
        if self._arena.family is not other._arena.family:
            raise ValueError("Concatenation requires the identical stable family object.")

    def transform(self, action: int | str) -> ResidualRope:
        f = self._arena.action_id(action)
        self._arena.stats.transform_calls += 1
        return self._next[f]

    def concat(self, other: ResidualRope) -> ResidualRope:
        self._compatible(other)
        if self._root is None:
            return other
        if other._root is None:
            return self
        arena = self._arena
        residuals = self._root.residuals
        roots = [arena._join(self._next[f]._root,
                             other._next[residuals[f]]._root)
                 for f in range(arena.q)]
        return arena._views(roots)

    def split(self, k: int) -> tuple[ResidualRope, ResidualRope]:
        self._boundary(k)
        arena = self._arena
        identity = arena.family.identity
        prefix, suffix = arena._split(self._root, k)
        prefix_roots: list[_Node | None] = [None] * arena.q
        suffix_roots: list[_Node | None] = [None] * arena.q
        assigned = [False] * arena.q
        lengths = (0,) * arena.q if prefix is None else prefix.image_lengths
        residuals = tuple(range(arena.q)) if prefix is None else prefix.residuals
        for f in range(arena.q):
            if f == identity:
                left, right = prefix, suffix
            else:
                left, right = arena._split(self._next[f]._root, lengths[f])
            prefix_roots[f] = left
            residual = residuals[f]
            if assigned[residual]:
                raise ValueError("Prefix residual map is not a permutation.")
            assigned[residual] = True
            suffix_roots[residual] = right
        return arena._views(prefix_roots), arena._views(suffix_roots)

    def get(self, index: int) -> Any:
        if not isinstance(index, int) or not 0 <= index < self.length:
            raise IndexError("Index outside rope.")
        node = self._root
        while node is not None:
            self._arena.stats.get_steps += 1
            if node.left is None:
                return node.token
            assert node.right is not None
            if index < node.left.size:
                node = node.left
            else:
                index -= node.left.size
                node = node.right
        raise AssertionError("A validated position had no leaf.")

    def __getitem__(self, index: int) -> Any:
        return self.get(index)

    def insert(self, position: int,
               tokens: Iterable[Any] | ResidualRope) -> ResidualRope:
        self._boundary(position)
        inserted = tokens if isinstance(tokens, ResidualRope) else self._arena.from_tokens(tokens)
        self._compatible(inserted)
        if inserted.length == 0:
            return self
        left, right = self.split(position)
        return left.concat(inserted).concat(right)

    def delete(self, start: int, stop: int) -> ResidualRope:
        self._range(start, stop)
        if start == stop:
            return self
        left, tail = self.split(start)
        _, right = tail.split(stop - start)
        return left.concat(right)

    def replace(self, index: int, token: Any) -> ResidualRope:
        if not isinstance(index, int) or not 0 <= index < self.length:
            raise IndexError("Index outside rope.")
        left, tail = self.split(index)
        _, right = tail.split(1)
        return left.concat(self._arena.from_tokens((token,))).concat(right)

    def range_transform(self, start: int, stop: int,
                        action: int | str) -> ResidualRope:
        self._range(start, stop)
        f = self._arena.action_id(action)
        if start == stop or f == self._arena.family.identity:
            return self
        left, tail = self.split(start)
        middle, right = tail.split(stop - start)
        return left.concat(middle.transform(f)).concat(right)

    def __iter__(self) -> Iterator[Any]:
        if self._root is None:
            return
        stack = [self._root]
        while stack:
            node = stack.pop()
            if node.left is None:
                yield node.token
            else:
                assert node.right is not None
                stack.append(node.right)
                stack.append(node.left)

    def to_list(self) -> list[Any]:
        return list(self)

    def reachable_counts(self) -> dict[str, int]:
        """Count reachable records, not logical repetitions in shared subtrees."""
        views: set[int] = set()
        nodes: set[int] = set()
        leaves = 0
        pending_views = [self]
        pending_nodes: list[_Node] = []
        edges = 0
        max_root_length = 0
        while pending_views:
            view = pending_views.pop()
            if id(view) in views:
                continue
            views.add(id(view))
            edges += len(view._next)
            pending_views.extend(view._next)
            max_root_length = max(max_root_length, view.length)
            if view._root is not None:
                pending_nodes.append(view._root)
        while pending_nodes:
            node = pending_nodes.pop()
            if id(node) in nodes:
                continue
            nodes.add(id(node))
            if node.left is None:
                leaves += 1
            else:
                assert node.right is not None
                pending_nodes.extend((node.left, node.right))
        return {"control_records": len(views), "control_edges": edges,
                "plain_nodes": len(nodes), "plain_leaves": leaves,
                "summary_entries": self._arena.q * len(nodes),
                "max_root_length": max_root_length}

    def validate(self) -> dict[str, int]:
        """Recompute scalar/AVL invariants once per reachable distinct node.

        Does not enumerate all logical entries and does not increment counters.
        Semantic family laws and whole-image agreement need independent tests.
        """
        q = self._arena.q
        family = self._arena.family
        views: set[int] = set()
        nodes: set[int] = set()
        pending_views = [self]
        pending_nodes: list[_Node] = []
        while pending_views:
            view = pending_views.pop()
            if id(view) in views:
                continue
            views.add(id(view))
            assert view._arena.family is family
            assert len(view._next) == q
            assert view._next[family.identity] is view
            assert view.length <= self.length
            for f in range(q):
                for g in range(q):
                    assert view._next[f]._next[g] is view._next[family.compose(g, f)]
            pending_views.extend(view._next)
            if view._root is not None:
                pending_nodes.append(view._root)
        while pending_nodes:
            node = pending_nodes.pop()
            if id(node) in nodes:
                continue
            nodes.add(id(node))
            assert len(node.image_lengths) == len(node.residuals) == q
            assert sorted(node.residuals) == list(range(q))
            assert node.image_lengths[family.identity] == node.size
            assert node.residuals[family.identity] == family.identity
            assert all(0 <= count <= node.size for count in node.image_lengths)
            if node.left is None:
                assert node.right is None and node.size == node.height == 1
                outputs = [family.step(f, node.token) for f in range(q)]
                assert node.image_lengths == tuple(len(out) for out, _ in outputs)
                assert node.residuals == tuple(state for _, state in outputs)
            else:
                assert node.right is not None
                left, right = node.left, node.right
                assert node.size == left.size + right.size
                assert node.height == 1 + max(left.height, right.height)
                assert abs(left.height - right.height) <= 1
                assert node.image_lengths == tuple(
                    left.image_lengths[f] + right.image_lengths[left.residuals[f]]
                    for f in range(q))
                assert node.residuals == tuple(right.residuals[left.residuals[f]]
                                                for f in range(q))
                pending_nodes.extend((left, right))
        return self.reachable_counts()


def tokenize(text: str, marker_char: str = "|") -> tuple[Any, ...]:
    if len(marker_char) != 1:
        raise ValueError("The display marker must be one character.")
    return tuple(MARK if char == marker_char else char for char in text)


def render_tokens(tokens: Iterable[Any], marker_char: str = "|") -> str:
    return "".join(marker_char if token is MARK else str(token) for token in tokens)


def _smoke_test() -> None:
    arena = Arena()
    rope = arena.from_tokens(tokenize("ab|cde|fg"))
    assert render_tokens(rope) == "ab|cde|fg"
    assert render_tokens(rope.transform(Action.O)) == "abfg"
    assert render_tokens(rope.transform(Action.H)) == "cde"
    left, right = rope.split(4)
    assert render_tokens(left) == "ab|c"
    assert render_tokens(right) == "de|fg"
    assert render_tokens(right.transform(Action.O)) == "de"
    assert render_tokens(left.concat(right)) == "ab|cde|fg"
    edited = rope.insert(0, (MARK,))
    assert render_tokens(edited.transform(Action.O)) == "cde"
    assert render_tokens(rope.transform(Action.O)) == "abfg"
    assert rope.transform(Action.Z).reachable_counts()["plain_nodes"] == 0
    for version in (rope, left, right, edited):
        version.validate()
    print("ResidualRope smoke test passed.")


if __name__ == "__main__":
    _smoke_test()
