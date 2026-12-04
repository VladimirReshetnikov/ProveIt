"""Lazy, reversible, weight-measured 2--3 finger trees.

Leaves supply ``weight: int > 0`` and ``reversed()``.  Reversing a leaf must
take constant time, preserve its weight, and reverse its denotation (hence
be an involution up to denotation).  Leaves must be immutable.  A tree caches both the number
of leaves (``count_atoms``) and the sum of their weights (``total_weight``).

The balancing is the ordinary Hinze--Paterson construction.  Recursive
endpoint carries and middle removals are memoized suspensions; safe-to-
dangerous digit transitions force a shared middle to weak head normal form.
Concatenation and splitting follow the standard recursive algorithms.
Immutable orientation handles occur at *both* tree and internal-node levels,
so reversal never walks a stored subtree.  Memoization mutates only private
evaluation cells, never the represented sequence.

Bounds, in the unit-cost model and with a constant-time leaf protocol:
  - endpoints: O(1) amortized, including branching persistence;
  - concat: O(1 + log(min(a,b)+1)) amortized for a,b atom counts;
  - split: O(1 + log(min(j,a-j)+1)) amortized at atom j;
  - reverse, cached measures and inspection of public endpoints: O(1).
These are the standard lazy finger-tree bounds, not a new balancing claim.

This Python reference uses recursion for concat/split and for forcing a
scheduled cascade.  Extremely deep compressed trees can exceed Python's
recursion limit.  It does not claim stack-independent operation on trees
whose logical atom counts exceed exponentially large machine-word bounds.
Counters are optional diagnostics and have no effect on semantics.

Every tree returned by the public construction/update/split API has an
evaluated root.  Only its private middle can be suspended.  Endpoint
inspection therefore does not unexpectedly evaluate a suspended public root.
Memo cells and counters are sequential reference code, not a thread-safe API.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Iterable, Iterator, Optional, Protocol


class Leaf(Protocol):
    @property
    def weight(self) -> int: ...

    def reversed(self) -> "Leaf": ...


_COUNTERS = {
    "tree_visits": 0,
    "node_visits": 0,
    "created_cells": 0,
    "created_nodes": 0,
    "created_refs": 0,
    "forced_thunks": 0,
    "view_cache_hits": 0,
}
_COUNTING = False


def enable_counters(enabled: bool = True) -> None:
    """Enable optional operation counters (not a concurrent instrumentation API)."""
    global _COUNTING
    _COUNTING = enabled


def reset_counters() -> None:
    for key in _COUNTERS:
        _COUNTERS[key] = 0


def counters() -> dict[str, int]:
    return dict(_COUNTERS)


def reset_stats() -> None:
    """Reset and enable diagnostics; convenience API for artifact benchmarks."""
    enable_counters(True)
    reset_counters()


def stats_snapshot() -> dict[str, int]:
    return counters()


def _tick(key: str) -> None:
    if _COUNTING:
        _COUNTERS[key] += 1


@dataclass(frozen=True, slots=True)
class _NodeData:
    children: tuple[Any, ...]
    weight: int
    atoms: int


@dataclass(frozen=True, slots=True)
class _Node:
    data: _NodeData
    rev: bool = False

    @property
    def weight(self) -> int:
        return self.data.weight

    @property
    def atoms(self) -> int:
        return self.data.atoms


def _atoms(item: Any) -> int:
    return item.atoms if isinstance(item, _Node) else 1


def _reverse_item(item: Any) -> Any:
    if isinstance(item, _Node):
        # One wrapper, regardless of the node's depth.
        return _Node(item.data, not item.rev)
    return item.reversed()


def _children(node: _Node) -> tuple[Any, ...]:
    _tick("node_visits")
    if not node.rev:
        return node.data.children
    return tuple(_reverse_item(x) for x in reversed(node.data.children))


def _node(items: tuple[Any, ...]) -> _Node:
    assert len(items) in (2, 3)
    _tick("created_nodes")
    return _Node(_NodeData(items, sum(x.weight for x in items),
                           sum(_atoms(x) for x in items)))


@dataclass(frozen=True, slots=True)
class _Empty:
    pass


@dataclass(frozen=True, slots=True)
class _Single:
    item: Any


@dataclass(frozen=True, slots=True)
class _Deep:
    prefix: tuple[Any, ...]
    middle: "Tree"
    suffix: tuple[Any, ...]


_Shape = _Empty | _Single | _Deep
_UNSET = object()


class _Cell:
    """A shared memo cell with exact metadata even before evaluation."""

    __slots__ = ("weight", "atoms", "value", "thunk", "busy", "left", "right")

    def __init__(self, weight: int, atoms: int, value: Optional[_Shape] = None,
                 thunk: Optional[Callable[[], _Shape]] = None) -> None:
        self.weight = weight
        self.atoms = atoms
        self.value = value
        self.thunk = thunk
        self.busy = False
        # Physical views are shared even by independently created reverse refs.
        self.left: Any = _UNSET
        self.right: Any = _UNSET
        _tick("created_cells")

    def force(self) -> _Shape:
        if self.value is None:
            if self.busy:
                raise RuntimeError("cyclic finger-tree suspension")
            assert self.thunk is not None
            self.busy = True
            try:
                value = self.thunk()
                self.value = value
                self.thunk = None
                _tick("forced_thunks")
            finally:
                self.busy = False
        assert self.value is not None
        return self.value


@dataclass(frozen=True, slots=True)
class Tree:
    """An immutable logical orientation of a shared evaluation cell."""

    _cell: _Cell
    _rev: bool = False

    @property
    def weight(self) -> int:
        return self._cell.weight

    @property
    def atoms(self) -> int:
        return self._cell.atoms

    def __bool__(self) -> bool:
        return self._cell.atoms != 0


_EMPTY = Tree(_Cell(0, 0, _Empty()))


def empty() -> Tree:
    return _EMPTY


def count_atoms(tree: Tree) -> int:
    return tree.atoms


def total_weight(tree: Tree) -> int:
    return tree.weight


def reverse(tree: Tree) -> Tree:
    if not tree:
        return tree
    _tick("created_refs")
    return Tree(tree._cell, not tree._rev)


def _shape(tree: Tree) -> _Shape:
    _tick("tree_visits")
    value = tree._cell.force()
    if not tree._rev or isinstance(value, _Empty):
        return value
    if isinstance(value, _Single):
        return _Single(_reverse_item(value.item))
    return _Deep(tuple(_reverse_item(x) for x in reversed(value.suffix)),
                 reverse(value.middle),
                 tuple(_reverse_item(x) for x in reversed(value.prefix)))


def _single(item: Any) -> Tree:
    return Tree(_Cell(item.weight, _atoms(item), _Single(item)))


def _deep(prefix: tuple[Any, ...], middle: Tree,
          suffix: tuple[Any, ...]) -> Tree:
    assert 1 <= len(prefix) <= 4 and 1 <= len(suffix) <= 4
    weight = sum(x.weight for x in prefix) + middle.weight + sum(x.weight for x in suffix)
    atoms = sum(_atoms(x) for x in prefix) + middle.atoms + sum(_atoms(x) for x in suffix)
    return Tree(_Cell(weight, atoms, _Deep(prefix, middle, suffix)))


def _lazy(weight: int, atoms: int, thunk: Callable[[], Tree]) -> Tree:
    if atoms == 0:
        assert weight == 0
        return _EMPTY
    return Tree(_Cell(weight, atoms, thunk=lambda: _shape(thunk())))


def _from_digit(items: tuple[Any, ...]) -> Tree:
    size = len(items)
    if size == 0:
        return _EMPTY
    if size == 1:
        return _single(items[0])
    assert size <= 4
    return _deep(items[:1], _EMPTY, items[1:])


def _prepend(tree: Tree, item: Any) -> Tree:
    value = _shape(tree)
    if isinstance(value, _Empty):
        return _single(item)
    if isinstance(value, _Single):
        return _deep((item,), _EMPTY, (value.item,))
    prefix, middle, suffix = value.prefix, value.middle, value.suffix
    if len(prefix) == 4:
        a, b, c, d = prefix
        carry = _node((b, c, d))
        pending = _lazy(middle.weight + carry.weight, middle.atoms + carry.atoms,
                        lambda: _prepend(middle, carry))
        return _deep((item, a), pending, suffix)
    if len(prefix) == 3:
        # Discharge the shared debit before this digit becomes dangerous.
        _shape(middle)
    return _deep((item,) + prefix, middle, suffix)


def _append(tree: Tree, item: Any) -> Tree:
    value = _shape(tree)
    if isinstance(value, _Empty):
        return _single(item)
    if isinstance(value, _Single):
        return _deep((value.item,), _EMPTY, (item,))
    prefix, middle, suffix = value.prefix, value.middle, value.suffix
    if len(suffix) == 4:
        a, b, c, d = suffix
        carry = _node((a, b, c))
        pending = _lazy(middle.weight + carry.weight, middle.atoms + carry.atoms,
                        lambda: _append(middle, carry))
        return _deep(prefix, pending, (d, item))
    if len(suffix) == 3:
        _shape(middle)
    return _deep(prefix, middle, suffix + (item,))


def _check_leaf(item: Leaf) -> None:
    if not isinstance(item.weight, int) or item.weight <= 0:
        raise ValueError("finger-tree leaves require a positive integer weight")


def prepend(tree: Tree, item: Leaf) -> Tree:
    _check_leaf(item)
    return _prepend(tree, item)


def append(tree: Tree, item: Leaf) -> Tree:
    _check_leaf(item)
    return _append(tree, item)


def from_items(items: Iterable[Leaf]) -> Tree:
    tree = empty()
    for item in items:
        tree = append(tree, item)
    return tree


def front(tree: Tree) -> Any:
    value = _shape(tree)
    if isinstance(value, _Empty):
        raise IndexError("front of empty finger tree")
    if isinstance(value, _Single):
        return value.item
    return value.prefix[0]


def back(tree: Tree) -> Any:
    value = _shape(tree)
    if isinstance(value, _Empty):
        raise IndexError("back of empty finger tree")
    if isinstance(value, _Single):
        return value.item
    return value.suffix[-1]


def _physical_left(cell: _Cell) -> tuple[Any, Tree]:
    if cell.left is not _UNSET:
        _tick("view_cache_hits")
        return cell.left
    value = cell.force()
    if isinstance(value, _Empty):
        raise IndexError("view_left of empty finger tree")
    if isinstance(value, _Single):
        result = (value.item, _EMPTY)
    else:
        prefix, middle, suffix = value.prefix, value.middle, value.suffix
        item = prefix[0]
        if len(prefix) > 1:
            if len(prefix) == 2:
                _shape(middle)
            rest = _deep(prefix[1:], middle, suffix)
        elif not middle:
            rest = _from_digit(suffix)
        else:
            borrowed = front(middle)
            assert isinstance(borrowed, _Node)
            # Do not remove the middle's head eagerly: that would cascade.
            pending = _lazy(middle.weight - borrowed.weight,
                            middle.atoms - borrowed.atoms,
                            lambda: view_left(middle)[1])
            rest = _deep(_children(borrowed), pending, suffix)
        result = (item, rest)
    cell.left = result
    return result


def _physical_right(cell: _Cell) -> tuple[Tree, Any]:
    if cell.right is not _UNSET:
        _tick("view_cache_hits")
        return cell.right
    value = cell.force()
    if isinstance(value, _Empty):
        raise IndexError("view_right of empty finger tree")
    if isinstance(value, _Single):
        result = (_EMPTY, value.item)
    else:
        prefix, middle, suffix = value.prefix, value.middle, value.suffix
        item = suffix[-1]
        if len(suffix) > 1:
            if len(suffix) == 2:
                _shape(middle)
            rest = _deep(prefix, middle, suffix[:-1])
        elif not middle:
            rest = _from_digit(prefix)
        else:
            borrowed = back(middle)
            assert isinstance(borrowed, _Node)
            pending = _lazy(middle.weight - borrowed.weight,
                            middle.atoms - borrowed.atoms,
                            lambda: view_right(middle)[0])
            rest = _deep(prefix, pending, _children(borrowed))
        result = (rest, item)
    cell.right = result
    return result


def view_left(tree: Tree) -> tuple[Any, Tree]:
    _tick("tree_visits")
    if tree._rev:
        rest, item = _physical_right(tree._cell)
        return _reverse_item(item), reverse(rest)
    return _physical_left(tree._cell)


def view_right(tree: Tree) -> tuple[Tree, Any]:
    _tick("tree_visits")
    if tree._rev:
        item, rest = _physical_left(tree._cell)
        return reverse(rest), _reverse_item(item)
    return _physical_right(tree._cell)


def _groups(items: tuple[Any, ...]) -> tuple[_Node, ...]:
    """Partition 2..12 items into 2/3 groups without a singleton."""
    size = len(items)
    assert size >= 2
    out: list[_Node] = []
    at = 0
    while size - at > 4:
        out.append(_node(items[at:at + 3]))
        at += 3
    remain = items[at:]
    if len(remain) == 4:
        out.append(_node(remain[:2]))
        out.append(_node(remain[2:]))
    else:
        out.append(_node(remain))
    return tuple(out)


def _app3(left: Tree, between: tuple[Any, ...], right: Tree) -> Tree:
    lval = _shape(left)
    rval = _shape(right)
    if isinstance(lval, _Empty):
        result = right
        for item in reversed(between):
            result = _prepend(result, item)
        return result
    if isinstance(rval, _Empty):
        result = left
        for item in between:
            result = _append(result, item)
        return result
    if isinstance(lval, _Single):
        result = right
        for item in reversed(between):
            result = _prepend(result, item)
        return _prepend(result, lval.item)
    if isinstance(rval, _Single):
        result = left
        for item in between:
            result = _append(result, item)
        return _append(result, rval.item)
    nodes = _groups(lval.suffix + between + rval.prefix)
    middle = _app3(lval.middle, nodes, rval.middle)
    return _deep(lval.prefix, middle, rval.suffix)


def concat(left: Tree, right: Tree) -> Tree:
    if not left:
        return right
    if not right:
        return left
    return _app3(left, (), right)


def _deep_left(prefix: tuple[Any, ...], middle: Tree,
               suffix: tuple[Any, ...]) -> Tree:
    if prefix:
        return _deep(prefix, middle, suffix)
    if not middle:
        return _from_digit(suffix)
    node, rest = view_left(middle)
    return _deep(_children(node), rest, suffix)


def _deep_right(prefix: tuple[Any, ...], middle: Tree,
                suffix: tuple[Any, ...]) -> Tree:
    if suffix:
        return _deep(prefix, middle, suffix)
    if not middle:
        return _from_digit(prefix)
    rest, node = view_right(middle)
    return _deep(prefix, rest, _children(node))


def _split_digit(items: tuple[Any, ...], k: int
                 ) -> tuple[tuple[Any, ...], Any, int, tuple[Any, ...]]:
    for index, item in enumerate(items):
        if k < item.weight:
            return items[:index], item, k, items[index + 1:]
        k -= item.weight
    raise AssertionError("invalid weighted digit split")


def _split(tree: Tree, k: int) -> tuple[Tree, Any, int, Tree]:
    value = _shape(tree)
    if isinstance(value, _Single):
        return _EMPTY, value.item, k, _EMPTY
    assert isinstance(value, _Deep)
    prefix, middle, suffix = value.prefix, value.middle, value.suffix
    pweight = sum(x.weight for x in prefix)
    if k < pweight:
        before, item, offset, after = _split_digit(prefix, k)
        return (_from_digit(before), item, offset,
                _deep_left(after, middle, suffix))
    k -= pweight
    if k < middle.weight:
        ml, node, inner, mr = _split(middle, k)
        before, item, offset, after = _split_digit(_children(node), inner)
        return (_deep_right(prefix, ml, before), item, offset,
                _deep_left(after, mr, suffix))
    k -= middle.weight
    before, item, offset, after = _split_digit(suffix, k)
    return (_deep_right(prefix, middle, before), item, offset,
            _from_digit(after))


def split_weight(tree: Tree, k: int) -> tuple[Tree, Any, int, Tree]:
    """Return (atoms before pivot, pivot, offset in pivot, atoms after pivot).

    ``k`` is a zero-based *weight* offset, 0 <= k < total_weight(tree).
    The pivot is retained whole; splitting a leaf itself belongs to its owner.
    """
    if not isinstance(k, int) or not 0 <= k < tree.weight:
        raise IndexError("weighted split offset outside the tree")
    return _split(tree, k)


def locate_weight(tree: Tree, k: int) -> tuple[Any, int]:
    """Locate a weighted offset without reconstructing either side of a split.

    The descent keeps an orientation bit instead of creating reversed tree or
    node wrappers.  Only the returned leaf may need ``leaf.reversed()``.  Lazy
    cells encountered on the route can be evaluated and memoized, so an initial
    lookup can allocate deferred work; an already evaluated route creates no
    tree cells or internal nodes.  The logarithmic bound is amortized and is
    in the number of atoms, independent of their positive weights.
    """
    if not isinstance(k, int) or not 0 <= k < tree.weight:
        raise IndexError("weighted lookup offset outside the tree")
    current: Any = tree
    flipped = False
    while True:
        if isinstance(current, Tree):
            _tick("tree_visits")
            if current._rev:
                k = current.weight - 1 - k
                flipped = not flipped
            value = current._cell.force()
            if isinstance(value, _Single):
                current = value.item
                continue
            assert isinstance(value, _Deep)
            for item in value.prefix:
                if k < item.weight:
                    current = item
                    break
                k -= item.weight
            else:
                if k < value.middle.weight:
                    current = value.middle
                    continue
                k -= value.middle.weight
                for item in value.suffix:
                    if k < item.weight:
                        current = item
                        break
                    k -= item.weight
                else:
                    raise AssertionError("invalid weighted tree lookup")
        elif isinstance(current, _Node):
            _tick("node_visits")
            if current.rev:
                k = current.weight - 1 - k
                flipped = not flipped
            for item in current.data.children:
                if k < item.weight:
                    current = item
                    break
                k -= item.weight
            else:
                raise AssertionError("invalid weighted node lookup")
        else:
            if flipped:
                return current.reversed(), current.weight - 1 - k
            return current, k


def iter_items(tree: Tree) -> Iterator[Any]:
    """Iterate leaves in logical order, using an explicit traversal stack."""
    pending: list[Any] = [tree]
    while pending:
        item = pending.pop()
        if isinstance(item, Tree):
            value = _shape(item)
            if isinstance(value, _Single):
                pending.append(value.item)
            elif isinstance(value, _Deep):
                pending.extend(reversed(value.suffix))
                pending.append(value.middle)
                pending.extend(reversed(value.prefix))
        elif isinstance(item, _Node):
            pending.extend(reversed(_children(item)))
        else:
            yield item
