"""Confluently persistent AVL ropes with contextual lazy actions.

The balancing code is conventional leaf-oriented AVL join/split.  Its extension
is the ``ActionPolicy.restrict`` hook: a pending action may use the *original*
left and right summaries to derive different actions for the two children.
Thus it can describe scans, not only pointwise maps.

Every node is immutable.  A pending tag is a single normalized policy value;
neither nodes nor policies are memoized or mutated by this module.  For a fixed
cost policy, apply is O(1), and concat/split/get/set/range actions are O(log n)
worst case, including arbitrary reuse of historical versions.  End updates
are logarithmic; this reference implementation does not claim finger-tree
endpoint bounds.

All ropes combined in an operation must share the same policy object.  Empty
ropes have summary None.  Nonempty summaries belong entirely to the policy;
the core stores lengths independently and passes length to composition.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Iterator, Protocol, TypeVar


class ActionPolicy(Protocol):
    """Algebra required by :class:`Rope`.

    ``compose(new, old, length)`` represents new(old(sequence)).
    ``restrict(tag, left_summary, right_summary)`` returns actions (a,b)
    satisfying tag(X ++ Y) = a(X) ++ b(Y).  The two supplied summaries are
    those *before* tag is applied.  ``apply_value`` acts on a singleton at
    local index zero.  Optional reversal support requires ``reverse_summary``
    and ``reverse_tag``.  The latter receives the original pre-tag summary and
    must satisfy reverse(tag(X)) = reverse_tag(tag, summary(X))(reverse(X)).
    Tags must preserve length and all methods must be pure.
    """

    def identity_tag(self) -> Any: ...
    def is_identity(self, tag: Any) -> bool: ...
    def leaf_summary(self, value: Any) -> Any: ...
    def combine(self, left: Any, right: Any) -> Any: ...
    def apply_summary(self, tag: Any, summary: Any) -> Any: ...
    def apply_value(self, tag: Any, value: Any) -> Any: ...
    def compose(self, new: Any, old: Any, length: int) -> Any: ...
    def restrict(self, tag: Any, left: Any, right: Any) -> tuple[Any, Any]: ...
    def reverse_summary(self, summary: Any) -> Any: ...
    def reverse_tag(self, tag: Any, original_input_summary: Any) -> Any: ...


@dataclass(slots=True)
class Stats:
    """Optional external counters; never part of the persistent structure.

    node_visits counts structural helper entries, not distinct addresses.
    policy_calls counts calls made by the core, not arithmetic within a policy.
    pushes counts exposures of nonidentity branch tags.  new_nodes includes
    temporary immutable nodes created during read-only descent.
    """

    node_visits: int = 0
    new_nodes: int = 0
    pushes: int = 0
    policy_calls: int = 0

    def reset(self) -> None:
        self.node_visits = self.new_nodes = self.pushes = self.policy_calls = 0

    def as_dict(self) -> dict[str, int]:
        return {
            "node_visits": self.node_visits,
            "new_nodes": self.new_nodes,
            "pushes": self.pushes,
            "policy_calls": self.policy_calls,
        }


@dataclass(frozen=True, slots=True)
class Leaf:
    value: Any
    summary: Any
    size: int = field(default=1, init=False)
    height: int = field(default=1, init=False)


@dataclass(frozen=True, slots=True)
class Branch:
    """Semantic value: pending(reverse**rev(left ++ right))."""

    left: Node
    right: Node
    summary: Any
    pending: Any
    size: int
    height: int
    rev: bool = False


Node = Leaf | Branch
MaybeNode = Node | None
T = TypeVar("T")


def _call(stats: Stats | None, method: Callable[..., T], *args: Any) -> T:
    if stats is not None:
        stats.policy_calls += 1
    return method(*args)


def _visit(stats: Stats | None) -> None:
    if stats is not None:
        stats.node_visits += 1


def _made(stats: Stats | None) -> None:
    if stats is not None:
        stats.new_nodes += 1


def _leaf(policy: ActionPolicy, value: Any, stats: Stats | None) -> Leaf:
    summary = _call(stats, policy.leaf_summary, value)
    _made(stats)
    return Leaf(value, summary)


def _branch(policy: ActionPolicy, left: Node, right: Node,
            stats: Stats | None) -> Branch:
    summary = _call(stats, policy.combine, left.summary, right.summary)
    tag = _call(stats, policy.identity_tag)
    _made(stats)
    return Branch(left, right, summary, tag, left.size + right.size,
                  1 + max(left.height, right.height))


def _apply(policy: ActionPolicy, node: MaybeNode, tag: Any,
           stats: Stats | None) -> MaybeNode:
    _visit(stats)
    if node is None or _call(stats, policy.is_identity, tag):
        return node
    summary = _call(stats, policy.apply_summary, tag, node.summary)
    if isinstance(node, Leaf):
        value = _call(stats, policy.apply_value, tag, node.value)
        _made(stats)
        return Leaf(value, summary)
    pending = _call(stats, policy.compose, tag, node.pending, node.size)
    _made(stats)
    return Branch(node.left, node.right, summary, pending,
                  node.size, node.height, node.rev)


def _reverse(policy: ActionPolicy, node: MaybeNode,
             stats: Stats | None) -> MaybeNode:
    """Reverse by conjugating the pending action, never by inverting it."""
    _visit(stats)
    if node is None or isinstance(node, Leaf):
        return node
    raw = _call(stats, policy.combine, node.left.summary, node.right.summary)
    if node.rev:
        raw = _call(stats, policy.reverse_summary, raw)
    pending = _call(stats, policy.reverse_tag, node.pending, raw)
    summary = _call(stats, policy.reverse_summary, node.summary)
    _made(stats)
    return Branch(node.left, node.right, summary, pending,
                  node.size, node.height, not node.rev)


def _children(policy: ActionPolicy, node: Branch,
              stats: Stats | None) -> tuple[Node, Node]:
    _visit(stats)
    if node.rev:
        left = _reverse(policy, node.right, stats)
        right = _reverse(policy, node.left, stats)
        assert left is not None and right is not None
    else:
        left, right = node.left, node.right
    if _call(stats, policy.is_identity, node.pending):
        return left, right
    if stats is not None:
        stats.pushes += 1
    # These are the original, untransformed-by-pending child summaries.
    a, b = _call(stats, policy.restrict, node.pending,
                 left.summary, right.summary)
    left = _apply(policy, left, a, stats)
    right = _apply(policy, right, b, stats)
    assert left is not None and right is not None
    return left, right


def _balance(policy: ActionPolicy, left: Node, right: Node,
             stats: Stats | None) -> Node:
    """Repair the at-most-two height difference produced by AVL join."""
    _visit(stats)
    if left.height > right.height + 1:
        assert isinstance(left, Branch)
        ll, lr = _children(policy, left, stats)
        if ll.height >= lr.height:
            return _branch(policy, ll, _branch(policy, lr, right, stats), stats)
        assert isinstance(lr, Branch)
        lrl, lrr = _children(policy, lr, stats)
        return _branch(policy, _branch(policy, ll, lrl, stats),
                       _branch(policy, lrr, right, stats), stats)
    if right.height > left.height + 1:
        assert isinstance(right, Branch)
        rl, rr = _children(policy, right, stats)
        if rr.height >= rl.height:
            return _branch(policy, _branch(policy, left, rl, stats), rr, stats)
        assert isinstance(rl, Branch)
        rll, rlr = _children(policy, rl, stats)
        return _branch(policy, _branch(policy, left, rll, stats),
                       _branch(policy, rlr, rr, stats), stats)
    return _branch(policy, left, right, stats)


def _join(policy: ActionPolicy, left: MaybeNode, right: MaybeNode,
          stats: Stats | None) -> MaybeNode:
    _visit(stats)
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        assert isinstance(left, Branch)
        ll, lr = _children(policy, left, stats)
        return _balance(policy, ll, _join_nonempty(policy, lr, right, stats), stats)
    if right.height > left.height + 1:
        assert isinstance(right, Branch)
        rl, rr = _children(policy, right, stats)
        return _balance(policy, _join_nonempty(policy, left, rl, stats), rr, stats)
    return _branch(policy, left, right, stats)


def _join_nonempty(policy: ActionPolicy, left: Node, right: Node,
                   stats: Stats | None) -> Node:
    result = _join(policy, left, right, stats)
    assert result is not None
    return result


def _split(policy: ActionPolicy, node: MaybeNode, index: int,
           stats: Stats | None) -> tuple[MaybeNode, MaybeNode]:
    _visit(stats)
    if index == 0:
        return None, node
    assert node is not None
    if index == node.size:
        return node, None
    assert isinstance(node, Branch)
    left, right = _children(policy, node, stats)
    if index == left.size:
        return left, right
    if index < left.size:
        a, b = _split(policy, left, index, stats)
        return a, _join(policy, b, right, stats)
    a, b = _split(policy, right, index - left.size, stats)
    return _join(policy, left, a, stats), b


def _get(policy: ActionPolicy, node: Node, index: int,
         stats: Stats | None) -> Any:
    while isinstance(node, Branch):
        _visit(stats)
        left, right = _children(policy, node, stats)
        if index < left.size:
            node = left
        else:
            index -= left.size
            node = right
    _visit(stats)
    return node.value


def _set(policy: ActionPolicy, node: Node, index: int, value: Any,
         stats: Stats | None) -> Node:
    _visit(stats)
    if isinstance(node, Leaf):
        return _leaf(policy, value, stats)
    left, right = _children(policy, node, stats)
    if index < left.size:
        return _branch(policy, _set(policy, left, index, value, stats), right, stats)
    return _branch(policy, left,
                   _set(policy, right, index - left.size, value, stats), stats)


@dataclass(frozen=True, slots=True)
class Rope:
    """Immutable sequence with a shared, pure contextual-action policy."""

    policy: ActionPolicy
    root: MaybeNode = None

    @classmethod
    def empty(cls, policy: ActionPolicy) -> Rope:
        return cls(policy)

    @classmethod
    def from_values(cls, policy: ActionPolicy, values: Iterable[Any],
                    stats: Stats | None = None) -> Rope:
        data = tuple(values)

        def build(lo: int, hi: int) -> MaybeNode:
            if lo == hi:
                return None
            if hi - lo == 1:
                return _leaf(policy, data[lo], stats)
            mid = (lo + hi) // 2
            left, right = build(lo, mid), build(mid, hi)
            assert left is not None and right is not None
            return _branch(policy, left, right, stats)

        return cls(policy, build(0, len(data)))

    def __len__(self) -> int:
        return 0 if self.root is None else self.root.size

    @property
    def height(self) -> int:
        return 0 if self.root is None else self.root.height

    @property
    def summary(self) -> Any:
        return None if self.root is None else self.root.summary

    def apply(self, tag: Any, stats: Stats | None = None) -> Rope:
        """Return the whole-sequence transformation, allocating at most one node."""
        return Rope(self.policy, _apply(self.policy, self.root, tag, stats))

    def reverse(self, stats: Stats | None = None) -> Rope:
        """Reverse in constant policy work, retaining the original version.

        The policy must implement reverse_summary and reverse_tag.  The latter
        receives the action's original input summary, not its output summary.
        """
        return Rope(self.policy, _reverse(self.policy, self.root, stats))

    def concat(self, other: Rope, stats: Stats | None = None) -> Rope:
        if self.policy is not other.policy:
            raise ValueError("concatenated ropes must share the same policy object")
        return Rope(self.policy, _join(self.policy, self.root, other.root, stats))

    def split(self, index: int, stats: Stats | None = None) -> tuple[Rope, Rope]:
        if not 0 <= index <= len(self):
            raise IndexError("split index outside [0, length]")
        a, b = _split(self.policy, self.root, index, stats)
        return Rope(self.policy, a), Rope(self.policy, b)

    def get(self, index: int, stats: Stats | None = None) -> Any:
        if not 0 <= index < len(self):
            raise IndexError("element index outside [0, length)")
        assert self.root is not None
        return _get(self.policy, self.root, index, stats)

    def set(self, index: int, value: Any, stats: Stats | None = None) -> Rope:
        if not 0 <= index < len(self):
            raise IndexError("element index outside [0, length)")
        assert self.root is not None
        return Rope(self.policy, _set(self.policy, self.root, index, value, stats))

    def slice(self, start: int, stop: int, stats: Stats | None = None) -> Rope:
        if not 0 <= start <= stop <= len(self):
            raise IndexError("slice must satisfy 0 <= start <= stop <= length")
        prefix, _ = self.split(stop, stats)
        _, middle = prefix.split(start, stats)
        return middle

    def apply_range(self, start: int, stop: int, tag: Any,
                    stats: Stats | None = None) -> Rope:
        """Apply a scan/action whose local origin is the beginning of this range."""
        if not 0 <= start <= stop <= len(self):
            raise IndexError("range must satisfy 0 <= start <= stop <= length")
        if start == stop:
            return self
        left, tail = self.split(start, stats)
        middle, right = tail.split(stop - start, stats)
        return left.concat(middle.apply(tag, stats), stats).concat(right, stats)

    def append(self, value: Any, stats: Stats | None = None) -> Rope:
        one = Rope(self.policy, _leaf(self.policy, value, stats))
        return self.concat(one, stats)

    def prepend(self, value: Any, stats: Stats | None = None) -> Rope:
        one = Rope(self.policy, _leaf(self.policy, value, stats))
        return one.concat(self, stats)

    def pop_left(self, stats: Stats | None = None) -> tuple[Any, Rope]:
        if self.root is None:
            raise IndexError("pop from an empty rope")
        one, rest = self.split(1, stats)
        return one.get(0, stats), rest

    def pop_right(self, stats: Stats | None = None) -> tuple[Rope, Any]:
        if self.root is None:
            raise IndexError("pop from an empty rope")
        rest, one = self.split(len(self) - 1, stats)
        return rest, one.get(0, stats)

    def iter_values(self, stats: Stats | None = None) -> Iterator[Any]:
        """Enumerate occurrences, so a DAG-shared block is output every time."""
        stack = [] if self.root is None else [self.root]
        while stack:
            node = stack.pop()
            _visit(stats)
            if isinstance(node, Leaf):
                yield node.value
            else:
                left, right = _children(self.policy, node, stats)
                stack.append(right)
                stack.append(left)

    def to_list(self, stats: Stats | None = None) -> list[Any]:
        return list(self.iter_values(stats))

    def audit(self, check_summaries: bool = True) -> dict[str, int]:
        """Check immutable DAG invariants without expanding shared occurrences.

        This validation operation is linear in reachable distinct nodes.  It
        deliberately does not contribute to operation counters.
        """
        seen: set[int] = set()
        branches = leaves = 0

        def visit(node: Node) -> None:
            nonlocal branches, leaves
            key = id(node)
            if key in seen:
                return
            seen.add(key)
            if isinstance(node, Leaf):
                leaves += 1
                assert node.size == node.height == 1
                if check_summaries:
                    assert node.summary == self.policy.leaf_summary(node.value)
                return
            branches += 1
            visit(node.left)
            visit(node.right)
            assert node.size == node.left.size + node.right.size
            assert node.height == 1 + max(node.left.height, node.right.height)
            assert abs(node.left.height - node.right.height) <= 1
            if check_summaries:
                raw = self.policy.combine(node.left.summary, node.right.summary)
                if node.rev:
                    raw = self.policy.reverse_summary(raw)
                assert node.summary == self.policy.apply_summary(node.pending, raw)

        if self.root is not None:
            visit(self.root)
        return {"expanded_size": len(self), "height": self.height,
                "unique_nodes": len(seen), "branches": branches, "leaves": leaves}
