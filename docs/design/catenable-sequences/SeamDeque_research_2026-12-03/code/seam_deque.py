"""SeamDeque: a persistent catenable deque of signed ancestry intervals.

The new layer is the normalized interval algebra and its seam invariant.
The outer balancing algorithm is a reversible lazy Hinze--Paterson finger tree.
The concrete dynamic ancestor backend is Myers's two-link stack, NOT the
constant-time Alstrup--Holm data structure. Bulk imports can additionally use
an indexed path, which makes queries within that imported path constant time.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Iterable, Iterator

import finger_tree as ft


@dataclass(slots=True)
class ArenaStats:
    published: int = 0
    ancestor_queries: int = 0
    ancestor_steps: int = 0
    indexed_hits: int = 0

    def reset_work(self) -> None:
        self.ancestor_queries = self.ancestor_steps = self.indexed_hits = 0


@dataclass(eq=False, slots=True)
class _PathIndex:
    parent: "_Node"
    nodes: list["_Node"] = field(default_factory=list)


@dataclass(eq=False, frozen=True, slots=True)
class _Node:
    arena: "Arena"
    parent: "_Node | None"
    jump: "_Node | None"
    depth: int
    value: Any
    path: _PathIndex | None = None


class Arena:
    """Append-only topology with constant link work per new node.

    Old parent/value/depth/jump fields never change. Only statistics and a
    bulk path's not-yet-published suffix change. The abstraction is sequential;
    thread safety and bounded-latency allocation are not claimed.
    """

    def __init__(self) -> None:
        self.stats = ArenaStats()
        self.root = _Node(self, None, None, 0, None)

    def _publish(self, parent: _Node, value: Any, path: _PathIndex | None) -> _Node:
        if parent.arena is not self:
            raise ValueError("parent belongs to another arena")
        q = parent.jump
        if q is not None and q.jump is not None and parent.depth - q.depth == q.depth - q.jump.depth:
            jump = q.jump
        else:
            jump = parent
        node = _Node(self, parent, jump, parent.depth + 1, value, path)
        self.stats.published += 1
        if path is not None:
            path.nodes.append(node)
        return node

    def add_leaf(self, parent: _Node, value: Any) -> _Node:
        return self._publish(parent, value, None)

    def import_path(self, values: Iterable[Any], indexed: bool = True) -> "Piece | None":
        path = _PathIndex(self.root) if indexed else None
        tail = self.root
        base = None
        for value in values:
            tail = self._publish(tail, value, path)
            if base is None:
                base = tail
        return None if base is None else Piece(self.root, base, tail, 1)

    def ancestor(self, node: _Node, depth: int) -> _Node:
        """Ancestor at an absolute depth; O(log historical depth) worst case."""
        if node.arena is not self or not 0 <= depth <= node.depth:
            raise ValueError("invalid ancestor query")
        self.stats.ancestor_queries += 1
        while node.depth > depth:
            path = node.path
            if path is not None and depth >= path.parent.depth:
                self.stats.indexed_hits += 1
                return path.parent if depth == path.parent.depth else path.nodes[depth - path.parent.depth - 1]
            jump = node.jump
            assert jump is not None and node.parent is not None
            node = jump if jump.depth >= depth else node.parent
            self.stats.ancestor_steps += 1
        return node


@dataclass(eq=False, frozen=True, slots=True)
class Piece:
    """Nonempty (anchor, tail] path, with base=child after anchor.

    sign=+1 reads from base to tail; sign=-1 reads from tail to base.
    Singleton signs are retained: changing them changes the seam accounting.
    """

    anchor: _Node
    base: _Node
    tail: _Node
    sign: int

    @property
    def weight(self) -> int:
        return self.tail.depth - self.anchor.depth

    @property
    def arena(self) -> Arena:
        return self.tail.arena

    def reversed(self) -> "Piece":
        return Piece(self.anchor, self.base, self.tail, -self.sign)

    def first_node(self) -> _Node:
        return self.base if self.sign == 1 else self.tail

    def last_node(self) -> _Node:
        return self.tail if self.sign == 1 else self.base

    def at_node(self, index: int) -> _Node:
        if not 0 <= index < self.weight:
            raise IndexError(index)
        if index == 0:
            return self.first_node()
        if index == self.weight - 1:
            return self.last_node()
        depth = self.anchor.depth + index + 1 if self.sign == 1 else self.tail.depth - index
        return self.arena.ancestor(self.tail, depth)

    def split(self, count: int) -> tuple["Piece | None", "Piece | None"]:
        if not 0 <= count <= self.weight:
            raise IndexError(count)
        if count == 0:
            return None, self
        if count == self.weight:
            return self, None
        # Query the child just above the cut; its parent is the other new endpoint.
        # Thus one query suffices even while retaining both cached bases.
        depth = self.anchor.depth + count + 1 if self.sign == 1 else self.tail.depth - count + 1
        base = self.arena.ancestor(self.tail, depth)
        cut = base.parent
        assert cut is not None
        low = Piece(self.anchor, self.base, cut, self.sign)
        high = Piece(cut, base, self.tail, self.sign)
        return (low, high) if self.sign == 1 else (high, low)

    def extend(self, value: Any) -> "Piece":
        return Piece(self.anchor, self.base, self.arena.add_leaf(self.tail, value), self.sign)

    def drop_first(self) -> "Piece | None":
        if self.weight == 1:
            return None
        if self.sign == -1:
            assert self.tail.parent is not None
            return Piece(self.anchor, self.base, self.tail.parent, self.sign)
        base = self.arena.ancestor(self.tail, self.anchor.depth + 2)
        return Piece(self.base, base, self.tail, self.sign)

    def drop_last(self) -> "Piece | None":
        if self.weight == 1:
            return None
        if self.sign == 1:
            assert self.tail.parent is not None
            return Piece(self.anchor, self.base, self.tail.parent, self.sign)
        base = self.arena.ancestor(self.tail, self.anchor.depth + 2)
        return Piece(self.base, base, self.tail, self.sign)

    def fuse(self, other: "Piece") -> "Piece | None":
        if self.sign != other.sign or self.arena is not other.arena:
            return None
        if self.sign == 1 and self.tail is other.anchor:
            return Piece(self.anchor, self.base, other.tail, 1)
        if self.sign == -1 and self.anchor is other.tail:
            return Piece(other.anchor, other.base, self.tail, -1)
        return None

    def __iter__(self) -> Iterator[Any]:
        node = self.tail
        if self.sign == -1:
            while node is not self.anchor:
                yield node.value
                assert node.parent is not None
                node = node.parent
        else:
            stack = []
            while node is not self.anchor:
                stack.append(node.value)
                assert node.parent is not None
                node = node.parent
            yield from reversed(stack)

    def validate(self) -> None:
        assert self.sign in (-1, 1) and self.weight > 0
        assert self.anchor.arena is self.arena and self.base.arena is self.arena
        assert self.base.parent is self.anchor
        assert self.arena.ancestor(self.tail, self.base.depth) is self.base


@dataclass(frozen=True, slots=True)
class SeamDeque:
    _tree: Any
    _default_arena: Arena

    @classmethod
    def empty(cls, arena: Arena | None = None) -> "SeamDeque":
        return cls(ft.empty(), Arena() if arena is None else arena)

    @classmethod
    def from_values(cls, values: Iterable[Any], *, indexed: bool = True, arena: Arena | None = None) -> "SeamDeque":
        arena = Arena() if arena is None else arena
        piece = arena.import_path(values, indexed=indexed)
        return cls(ft.empty() if piece is None else ft.append(ft.empty(), piece), arena)

    def __len__(self) -> int:
        return ft.total_weight(self._tree)

    @property
    def pieces(self) -> int:
        return ft.count_atoms(self._tree)

    @property
    def kappa(self) -> int:
        if not self.pieces:
            return 0
        return self.pieces - int(ft.front(self._tree).sign == -1) - int(ft.back(self._tree).sign == 1)

    def front(self) -> Any:
        if not self.pieces:
            raise IndexError("empty deque")
        return ft.front(self._tree).first_node().value

    def back(self) -> Any:
        if not self.pieces:
            raise IndexError("empty deque")
        return ft.back(self._tree).last_node().value

    def __getitem__(self, index: int) -> Any:
        if not 0 <= index < len(self):
            raise IndexError(index)
        piece, offset = ft.locate_weight(self._tree, index)
        return piece.at_node(offset).value

    def push_left(self, value: Any) -> "SeamDeque":
        first = ft.front(self._tree) if self.pieces else None
        if first is not None and first.sign == -1:
            _, rest = ft.view_left(self._tree)
            return SeamDeque(ft.prepend(rest, first.extend(value)), self._default_arena)
        arena = self._default_arena if first is None else first.arena
        node = arena.add_leaf(arena.root, value)
        return SeamDeque(ft.prepend(self._tree, Piece(arena.root, node, node, -1)), self._default_arena)

    def push_right(self, value: Any) -> "SeamDeque":
        last = ft.back(self._tree) if self.pieces else None
        if last is not None and last.sign == 1:
            rest, _ = ft.view_right(self._tree)
            return SeamDeque(ft.append(rest, last.extend(value)), self._default_arena)
        arena = self._default_arena if last is None else last.arena
        node = arena.add_leaf(arena.root, value)
        return SeamDeque(ft.append(self._tree, Piece(arena.root, node, node, 1)), self._default_arena)

    def pop_left(self) -> tuple[Any, "SeamDeque"]:
        if not self.pieces:
            raise IndexError("empty deque")
        piece, rest = ft.view_left(self._tree)
        shortened = piece.drop_first()
        tree = rest if shortened is None else ft.prepend(rest, shortened)
        return piece.first_node().value, SeamDeque(tree, self._default_arena)

    def pop_right(self) -> tuple["SeamDeque", Any]:
        if not self.pieces:
            raise IndexError("empty deque")
        rest, piece = ft.view_right(self._tree)
        shortened = piece.drop_last()
        tree = rest if shortened is None else ft.append(rest, shortened)
        return SeamDeque(tree, self._default_arena), piece.last_node().value

    def concat(self, other: "SeamDeque") -> "SeamDeque":
        if not self.pieces:
            return other
        if not other.pieces:
            return self
        fused = ft.back(self._tree).fuse(ft.front(other._tree))
        if fused is None:
            tree = ft.concat(self._tree, other._tree)
        else:
            left, _ = ft.view_right(self._tree)
            _, right = ft.view_left(other._tree)
            tree = ft.concat(ft.append(left, fused), right)
        return SeamDeque(tree, self._default_arena)

    def reverse(self) -> "SeamDeque":
        return SeamDeque(ft.reverse(self._tree), self._default_arena)

    def split_at(self, count: int) -> tuple["SeamDeque", "SeamDeque"]:
        if not 0 <= count <= len(self):
            raise IndexError(count)
        if count == 0:
            return SeamDeque.empty(self._default_arena), self
        if count == len(self):
            return self, SeamDeque.empty(self._default_arena)
        left, piece, offset, right = ft.split_weight(self._tree, count)
        p, q = piece.split(offset)
        if p is not None:
            left = ft.append(left, p)
        if q is not None:
            right = ft.prepend(right, q)
        return SeamDeque(left, self._default_arena), SeamDeque(right, self._default_arena)

    def slice(self, start: int, stop: int) -> "SeamDeque":
        if not 0 <= start <= stop <= len(self):
            raise IndexError((start, stop))
        _, rest = self.split_at(start)
        result, _ = rest.split_at(stop - start)
        return result

    def insert(self, index: int, value: Any) -> "SeamDeque":
        left, right = self.split_at(index)
        return left.push_right(value).concat(right)

    def set(self, index: int, value: Any) -> "SeamDeque":
        if not 0 <= index < len(self):
            raise IndexError(index)
        left, right = self.split_at(index)
        _, right = right.pop_left()
        return left.push_right(value).concat(right)

    def delete(self, index: int) -> "SeamDeque":
        if not 0 <= index < len(self):
            raise IndexError(index)
        left, right = self.split_at(index)
        _, right = right.pop_left()
        return left.concat(right)

    def __iter__(self) -> Iterator[Any]:
        for piece in ft.iter_items(self._tree):
            yield from piece

    def describe_pieces(self) -> list[tuple[int, int]]:
        return [(p.sign, p.weight) for p in ft.iter_items(self._tree)]

    def validate(self, *, ancestors: bool = True) -> None:
        pieces = list(ft.iter_items(self._tree))
        assert len(pieces) == self.pieces
        assert sum(p.weight for p in pieces) == len(self)
        assert 0 <= self.kappa <= self.pieces <= self.kappa + 2
        for piece in pieces:
            if ancestors:
                piece.validate()
        for a, b in zip(pieces, pieces[1:]):
            assert a.fuse(b) is None

