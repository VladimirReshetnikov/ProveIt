"""Prism: persistent sequences with an explicit family of stable projections.

The implementation uses strict, path-copied AVL ropes.  Class relabelings and
reversal are lazy *fields on copied roots*, never unary wrapper nodes.  Projection
roots are eagerly present, so erasing a class selects a tree whose leaves already
exclude that class.  No operation mutates a previously published node.

The finite class alphabet is ``range(q)``.  Payloads are opaque and are neither
copied nor inspected.  ``None`` (or ``-1``) in a relabeling table means erasure.
The stated structural operation costs exclude payload work and reclamation of
unreachable versions; keep source versions alive when instrumenting an update.

Only the standard library is required; Python 3.10 or newer is sufficient.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, fields
from typing import Any


@dataclass(frozen=True, slots=True)
class Record:
    label: int
    payload: Any


@dataclass(slots=True)
class Stats:
    """Optional structural counters; these are not wall-clock measurements."""

    node_copies: int = 0
    action_applications: int = 0
    projection_routes: int = 0
    node_visits: int = 0
    join_visits: int = 0
    split_visits: int = 0
    index_visits: int = 0
    leaf_reads: int = 0
    histogram_cells: int = 0
    tag_cells: int = 0
    label_table_reads: int = 0

    @property
    def nodes_created(self) -> int:
        return self.node_copies

    @property
    def apply_calls(self) -> int:
        return self.action_applications

    @property
    def routes(self) -> int:
        return self.projection_routes

    def reset(self) -> None:
        for field in fields(self):
            setattr(self, field.name, 0)

    def snapshot(self) -> dict[str, int]:
        return {field.name: getattr(self, field.name) for field in fields(self)}


def _check_q(q: int) -> None:
    if not isinstance(q, int) or isinstance(q, bool) or q < 1:
        raise ValueError("q must be a positive integer")


def _check_record(record: Record, q: int) -> None:
    if not isinstance(record, Record):
        raise TypeError("elements must be Record instances")
    if (
        not isinstance(record.label, int)
        or isinstance(record.label, bool)
        or not 0 <= record.label < q
    ):
        raise ValueError("record label is outside range(q)")


def _partial_map(mapping: Sequence[int | None], q: int) -> tuple[int | None, ...]:
    if len(mapping) != q:
        raise ValueError("a relabeling must have exactly q entries")
    result: list[int | None] = []
    for value in mapping:
        if value is None or value == -1:
            result.append(None)
        elif isinstance(value, int) and not isinstance(value, bool) and 0 <= value < q:
            result.append(value)
        else:
            raise ValueError("map entries must be labels, None, or -1")
    return tuple(result)


def _preimage(mask: int, mapping: tuple[int | None, ...]) -> int:
    answer = 0
    for source, target in enumerate(mapping):
        if target is not None and mask & (1 << target):
            answer |= 1 << source
    return answer


@dataclass(frozen=True, slots=True)
class _MaskIndex(Mapping[int, int]):
    """A small immutable sorted index with deterministic binary-search lookup."""

    masks: tuple[int, ...]

    def __getitem__(self, mask: int) -> int:
        position = bisect_left(self.masks, mask)
        if position == len(self.masks) or self.masks[position] != mask:
            raise KeyError(mask)
        return position

    def __iter__(self) -> Iterator[int]:
        return iter(self.masks)

    def __len__(self) -> int:
        return len(self.masks)


@dataclass(frozen=True, slots=True)
class ProjectionFamily:
    """Projection masks shared by every version of one sequence policy.

    The family must contain the full alphabet.  An operation is accepted only
    when the inverse image of every family mask is again a family member.
    Runtime lookups use binary search, costing O(log r) <= O(q) for r masks.
    """

    q: int
    masks: tuple[int, ...]
    index: _MaskIndex

    @classmethod
    def from_masks(cls, q: int, masks: Iterable[int]) -> ProjectionFamily:
        _check_q(q)
        full = (1 << q) - 1
        given = tuple(masks)
        if any(
            not isinstance(mask, int)
            or isinstance(mask, bool)
            or not 0 <= mask <= full
            for mask in given
        ):
            raise ValueError("projection masks must be integers in [0, 2**q)")
        ordered = tuple(sorted(set(given)))
        if full not in ordered:
            raise ValueError("a projection family must contain the full alphabet")
        return cls(q, ordered, _MaskIndex(ordered))

    @classmethod
    def full(cls, q: int) -> ProjectionFamily:
        _check_q(q)
        return cls.from_masks(q, range(1 << q))

    @classmethod
    def suffixes(cls, q: int) -> ProjectionFamily:
        _check_q(q)
        full = (1 << q) - 1
        return cls.from_masks(q, (full ^ ((1 << first) - 1) for first in range(q + 1)))

    @classmethod
    def intervals(cls, q: int) -> ProjectionFamily:
        _check_q(q)
        masks = {0}
        for first in range(q):
            for end in range(first + 1, q + 1):
                masks.add(((1 << end) - 1) ^ ((1 << first) - 1))
        return cls.from_masks(q, masks)

    @classmethod
    def from_generators(
        cls, q: int, generators: Iterable[Sequence[int | None]]
    ) -> ProjectionFamily:
        """Compile the least inverse-image-closed family containing 0 and full.

        This one-time breadth-first compiler uses a Python set for discovery.
        Sequence operations themselves use the deterministic sorted mask index.
        """

        _check_q(q)
        maps = tuple(_partial_map(mapping, q) for mapping in generators)
        full = (1 << q) - 1
        discovered = {0, full}
        queue = [0, full]
        cursor = 0
        while cursor < len(queue):
            mask = queue[cursor]
            cursor += 1
            for mapping in maps:
                before = _preimage(mask, mapping)
                if before not in discovered:
                    discovered.add(before)
                    queue.append(before)
        return cls.from_masks(q, discovered)

    @property
    def full_mask(self) -> int:
        return (1 << self.q) - 1

    @property
    def full_index(self) -> int:
        return len(self.masks) - 1

    @property
    def is_full(self) -> bool:
        return len(self.masks) == 1 << self.q

    def lookup(self, mask: int) -> int:
        if self.is_full and 0 <= mask <= self.full_mask:
            return mask
        return self.index[mask]

    def preimages(self, mapping: Sequence[int | None]) -> tuple[int, ...]:
        normalized = _partial_map(mapping, self.q)
        result = tuple(_preimage(mask, normalized) for mask in self.masks)
        for mask in result:
            try:
                self.index[mask]
            except KeyError as error:
                raise ValueError(
                    f"map is not admissible: preimage mask {mask} is outside the family"
                ) from error
        return result

    def admissible(self, mapping: Sequence[int | None]) -> bool:
        try:
            self.preimages(mapping)
        except (TypeError, ValueError):
            return False
        return True


@dataclass(frozen=True, slots=True)
class Node:
    """One AVL rope node; cached histogram already includes this node's tag.

    Leaves have ``record`` and no children.  Internal nodes have both children
    and no record.  A pending total map applies to all base records below this
    node, after any child maps.  ``rev`` reverses its represented order.
    """

    left: Node | None
    right: Node | None
    record: Record | None
    length: int
    height: int
    hist: tuple[int, ...]
    tag: tuple[int, ...] | None = None
    rev: bool = False


Root = Node | None


def _height(node: Root) -> int:
    return 0 if node is None else node.height


def _length(node: Root) -> int:
    return 0 if node is None else node.length


def _leaf(record: Record, q: int, stats: Stats | None) -> Node:
    histogram = [0] * q
    histogram[record.label] = 1
    if stats is not None:
        stats.node_copies += 1
        stats.histogram_cells += q
    return Node(None, None, record, 1, 1, tuple(histogram))


def _node(left: Root, right: Root, stats: Stats | None) -> Root:
    if left is None:
        return right
    if right is None:
        return left
    if stats is not None:
        stats.node_copies += 1
        stats.histogram_cells += len(left.hist)
    return Node(
        left,
        right,
        None,
        left.length + right.length,
        1 + max(left.height, right.height),
        tuple(a + b for a, b in zip(left.hist, right.hist)),
    )


def _act(node: Root, mapping: tuple[int, ...], stats: Stats | None) -> Root:
    """Apply a total, length-preserving map without reading any record."""

    if stats is not None:
        stats.action_applications += 1
    if node is None:
        return None
    q = len(mapping)
    if stats is not None:
        stats.histogram_cells += q
    # A map can differ outside the node's current support and still be a no-op.
    if all(count == 0 or mapping[label] == label for label, count in enumerate(node.hist)):
        return node
    histogram = [0] * q
    for label, count in enumerate(node.hist):
        histogram[mapping[label]] += count
    previous = node.tag
    composed = mapping if previous is None else tuple(mapping[previous[i]] for i in range(q))
    if stats is not None:
        stats.node_copies += 1
        stats.histogram_cells += q
        stats.tag_cells += q
    tag = None if all(value == i for i, value in enumerate(composed)) else composed
    return Node(
        node.left, node.right, node.record, node.length, node.height, tuple(histogram), tag, node.rev
    )


def _reverse(node: Root, stats: Stats | None) -> Root:
    if node is None or node.record is not None:
        return node
    if stats is not None:
        stats.node_copies += 1
    return Node(
        node.left, node.right, None, node.length, node.height, node.hist, node.tag, not node.rev
    )


def _children(node: Node, stats: Stats | None) -> tuple[Node, Node]:
    """Expose one level, distributing pending fields only to its two children."""

    assert node.record is None and node.left is not None and node.right is not None
    left, right = node.left, node.right
    if node.tag is not None:
        acted_left = _act(left, node.tag, stats)
        acted_right = _act(right, node.tag, stats)
        assert acted_left is not None and acted_right is not None
        left, right = acted_left, acted_right
    if node.rev:
        reversed_left = _reverse(right, stats)
        reversed_right = _reverse(left, stats)
        assert reversed_left is not None and reversed_right is not None
        left, right = reversed_left, reversed_right
    return left, right


def _balance(left: Root, right: Root, stats: Stats | None) -> Root:
    """Repair the at-most-two height discrepancy produced by AVL join."""

    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        ll, lr = _children(left, stats)
        if ll.height >= lr.height:
            return _node(ll, _node(lr, right, stats), stats)
        lrl, lrr = _children(lr, stats)
        return _node(_node(ll, lrl, stats), _node(lrr, right, stats), stats)
    if right.height > left.height + 1:
        rl, rr = _children(right, stats)
        if rr.height >= rl.height:
            return _node(_node(left, rl, stats), rr, stats)
        rll, rlr = _children(rl, stats)
        return _node(_node(left, rll, stats), _node(rlr, rr, stats), stats)
    return _node(left, right, stats)


def _join(left: Root, right: Root, stats: Stats | None) -> Root:
    if stats is not None:
        stats.join_visits += 1
        stats.node_visits += 1
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        ll, lr = _children(left, stats)
        return _balance(ll, _join(lr, right, stats), stats)
    if right.height > left.height + 1:
        rl, rr = _children(right, stats)
        return _balance(_join(left, rl, stats), rr, stats)
    return _node(left, right, stats)


def _split(node: Root, k: int, stats: Stats | None) -> tuple[Root, Root]:
    if stats is not None:
        stats.split_visits += 1
        stats.node_visits += 1
    if node is None:
        assert k == 0
        return None, None
    if k == 0:
        return None, node
    if k == node.length:
        return node, None
    assert 0 < k < node.length and node.record is None
    left, right = _children(node, stats)
    if k < left.length:
        prefix, tail = _split(left, k, stats)
        return prefix, _join(tail, right, stats)
    if k == left.length:
        return left, right
    head, suffix = _split(right, k - left.length, stats)
    return _join(left, head, stats), suffix


def _at(node: Root, index: int, stats: Stats | None) -> Record:
    assert node is not None and 0 <= index < node.length
    maps: list[tuple[int, ...]] = []
    reversed_order = False
    while True:
        if stats is not None:
            stats.index_visits += 1
            stats.node_visits += 1
        if node.tag is not None:
            maps.append(node.tag)
        reversed_order ^= node.rev
        if node.record is not None:
            if stats is not None:
                stats.leaf_reads += 1
            label = node.record.label
            for mapping in reversed(maps):
                label = mapping[label]
                if stats is not None:
                    stats.label_table_reads += 1
            return Record(label, node.record.payload)
        assert node.left is not None and node.right is not None
        first, second = (node.right, node.left) if reversed_order else (node.left, node.right)
        if index < first.length:
            node = first
        else:
            index -= first.length
            node = second


def _iter(node: Root, stats: Stats | None) -> Iterator[Record]:
    if node is None:
        return
    stack: list[tuple[Node, tuple[int, ...] | None, bool]] = [(node, None, False)]
    while stack:
        current, inherited, reverse_order = stack.pop()
        if stats is not None:
            stats.node_visits += 1
        own = current.tag
        if own is None:
            combined = inherited
        elif inherited is None:
            combined = own
        else:
            combined = tuple(inherited[value] for value in own)
            if stats is not None:
                stats.tag_cells += len(own)
        reverse_order ^= current.rev
        if current.record is not None:
            record = current.record
            label = record.label if combined is None else combined[record.label]
            if stats is not None:
                stats.leaf_reads += 1
                stats.label_table_reads += combined is not None
            yield Record(label, record.payload)
        else:
            assert current.left is not None and current.right is not None
            if reverse_order:
                stack.append((current.left, combined, True))
                stack.append((current.right, combined, True))
            else:
                stack.append((current.right, combined, False))
                stack.append((current.left, combined, False))


def _build(leaves: list[Node], first: int, end: int, stats: Stats | None) -> Root:
    count = end - first
    if count == 0:
        return None
    if count == 1:
        return leaves[first]
    middle = first + count // 2
    return _node(_build(leaves, first, middle, stats), _build(leaves, middle, end, stats), stats)


@dataclass(frozen=True, slots=True)
class Prism:
    """An immutable eager tuple of independently balanced projection roots."""

    family: ProjectionFamily
    roots: tuple[Root, ...]

    def __post_init__(self) -> None:
        if len(self.roots) != len(self.family.masks):
            raise ValueError("one root is required for every projection mask")

    @classmethod
    def empty(cls, q: int, family: ProjectionFamily | None = None) -> Prism:
        family = cls._family(q, family)
        return cls(family, (None,) * len(family.masks))

    @classmethod
    def from_records(
        cls,
        records: Iterable[Record],
        q: int,
        family: ProjectionFamily | None = None,
        stats: Stats | None = None,
    ) -> Prism:
        family = cls._family(q, family)
        source = list(records)
        for record in source:
            _check_record(record, q)
        atoms = [_leaf(record, q, stats) for record in source]
        roots: list[Root] = []
        for mask in family.masks:
            selected = [node for node, record in zip(atoms, source) if mask & (1 << record.label)]
            roots.append(_build(selected, 0, len(selected), stats))
        return cls(family, tuple(roots))

    @staticmethod
    def _family(q: int, family: ProjectionFamily | None) -> ProjectionFamily:
        _check_q(q)
        if family is None:
            return ProjectionFamily.full(q)
        if family.q != q:
            raise ValueError("family alphabet differs from q")
        return family

    @property
    def q(self) -> int:
        return self.family.q

    @property
    def masks(self) -> tuple[int, ...]:
        return self.family.masks

    @property
    def root(self) -> Root:
        return self.roots[self.family.full_index]

    def __len__(self) -> int:
        return _length(self.root)

    @property
    def histogram(self) -> tuple[int, ...]:
        root = self.root
        return (0,) * self.q if root is None else root.hist

    def projection_root(self, mask: int) -> Root:
        return self.roots[self.family.lookup(mask)]

    def relabel(self, mapping: Sequence[int | None], stats: Stats | None = None) -> Prism:
        """Stably erase/relabel classes using inverse-image routing alone."""

        partial = _partial_map(mapping, self.q)
        # Validate every route before allocating or publishing successor nodes.
        before = self.family.preimages(partial)
        # Erased source classes are absent from every selected projection.
        # Completing them by identity makes a pure filter an identity action.
        total = tuple(source if target is None else target for source, target in enumerate(partial))
        identity = all(target == source for source, target in enumerate(total))
        roots: list[Root] = []
        for mask in before:
            old_root = self.roots[self.family.lookup(mask)]
            if stats is not None:
                stats.projection_routes += 1
            roots.append(old_root if identity else _act(old_root, total, stats))
        return Prism(self.family, tuple(roots))

    def filter(self, mask: int, stats: Stats | None = None) -> Prism:
        return self.filter_mask(mask, stats)

    def filter_mask(self, mask: int, stats: Stats | None = None) -> Prism:
        """Pure class erasure by root selection, with no AVL-node allocations.

        Full families have direct mask indices and require O(r) pointer work.
        Other families validate every intersection before creating the result.
        """

        if not isinstance(mask, int) or not 0 <= mask <= self.family.full_mask:
            raise ValueError("invalid filter mask")
        selected: list[int] = []
        for projection in self.masks:
            try:
                selected.append(self.family.lookup(projection & mask))
            except KeyError as error:
                raise ValueError("filter is not admissible for this projection family") from error
        if stats is not None:
            stats.projection_routes += len(selected)
        return Prism(self.family, tuple(self.roots[position] for position in selected))

    def concat(self, other: Prism, stats: Stats | None = None) -> Prism:
        if self.family is not other.family and (
            self.q != other.q or self.masks != other.masks
        ):
            raise ValueError("concatenation requires matching alphabet and projection family")
        return Prism(
            self.family,
            tuple(_join(left, right, stats) for left, right in zip(self.roots, other.roots)),
        )

    def split(self, k: int, stats: Stats | None = None) -> tuple[Prism, Prism]:
        self._boundary(k)
        full_index = self.family.full_index
        full_left, full_right = _split(self.root, k, stats)
        counts = (0,) * self.q if full_left is None else full_left.hist
        left_roots: list[Root] = []
        right_roots: list[Root] = []
        for position, mask in enumerate(self.masks):
            if position == full_index:
                left, right = full_left, full_right
            else:
                projected_k = sum(counts[i] for i in range(self.q) if mask & (1 << i))
                left, right = _split(self.roots[position], projected_k, stats)
            left_roots.append(left)
            right_roots.append(right)
        return Prism(self.family, tuple(left_roots)), Prism(self.family, tuple(right_roots))

    def at(self, index: int, stats: Stats | None = None) -> Record:
        self._index(index)
        return _at(self.root, index, stats)

    def __getitem__(self, index: int) -> Record:
        return self.at(index)

    def set(self, index: int, record: Record, stats: Stats | None = None) -> Prism:
        self._index(index)
        _check_record(record, self.q)
        left, rest = self.split(index, stats)
        _, right = rest.split(1, stats)
        return left.push_back(record, stats).concat(right, stats)

    def push_front(self, record: Record, stats: Stats | None = None) -> Prism:
        _check_record(record, self.q)
        atom = _leaf(record, self.q, stats)
        bit = 1 << record.label
        return Prism(
            self.family,
            tuple(_join(atom, root, stats) if mask & bit else root for mask, root in zip(self.masks, self.roots)),
        )

    def push_back(self, record: Record, stats: Stats | None = None) -> Prism:
        _check_record(record, self.q)
        atom = _leaf(record, self.q, stats)
        bit = 1 << record.label
        return Prism(
            self.family,
            tuple(_join(root, atom, stats) if mask & bit else root for mask, root in zip(self.masks, self.roots)),
        )

    def pop_front(self, stats: Stats | None = None) -> tuple[Record, Prism]:
        record = self.at(0, stats)
        _, remainder = self.split(1, stats)
        return record, remainder

    def pop_back(self, stats: Stats | None = None) -> tuple[Record, Prism]:
        record = self.at(len(self) - 1, stats)
        remainder, _ = self.split(len(self) - 1, stats)
        return record, remainder

    def range_transform(
        self, first: int, end: int, mapping: Sequence[int | None], stats: Stats | None = None
    ) -> Prism:
        self._range(first, end)
        # Policy validity does not depend on the accidental support of a range.
        self.family.preimages(mapping)
        if first == end:
            return self
        left, rest = self.split(first, stats)
        middle, right = rest.split(end - first, stats)
        return left.concat(middle.relabel(mapping, stats), stats).concat(right, stats)

    def slice(self, first: int, end: int, stats: Stats | None = None) -> Prism:
        self._range(first, end)
        _, rest = self.split(first, stats)
        middle, _ = rest.split(end - first, stats)
        return middle

    def reverse(self, stats: Stats | None = None) -> Prism:
        return Prism(self.family, tuple(_reverse(root, stats) for root in self.roots))

    def to_list(self, stats: Stats | None = None) -> list[Record]:
        return list(_iter(self.root, stats))

    def __iter__(self) -> Iterator[Record]:
        return _iter(self.root, None)

    def _index(self, index: int) -> None:
        if not isinstance(index, int) or isinstance(index, bool) or not 0 <= index < len(self):
            raise IndexError("sequence index out of range")

    def _boundary(self, k: int) -> None:
        if not isinstance(k, int) or isinstance(k, bool) or not 0 <= k <= len(self):
            raise IndexError("split boundary out of range")

    def _range(self, first: int, end: int) -> None:
        self._boundary(first)
        self._boundary(end)
        if first > end:
            raise IndexError("range boundaries are reversed")


def reachable_nodes(sequence: Prism) -> Iterator[Node]:
    """Inspect the raw DAG once per node, across every retained projection root.

    This is an explicit diagnostic, never called by normal sequence operations.
    Its leaf payloads can be compared with surviving payloads to check that
    erasure selected compact trees rather than keeping masked-out leaves.
    """

    seen: set[int] = set()
    stack = [root for root in sequence.roots if root is not None]
    while stack:
        node = stack.pop()
        identity = id(node)
        if identity in seen:
            continue
        seen.add(identity)
        yield node
        if node.left is not None:
            stack.append(node.left)
        if node.right is not None:
            stack.append(node.right)


__all__ = ["Record", "Stats", "ProjectionFamily", "Node", "Prism", "reachable_nodes"]
