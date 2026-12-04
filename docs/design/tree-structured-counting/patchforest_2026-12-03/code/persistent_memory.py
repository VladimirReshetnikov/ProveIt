"""Fully persistent live memory using an immutable AVL dictionary.

This is a reference implementation of the generic memory transformation used in
the paper. It is NOT an implementation of top trees. A client program uses
integer addresses, immutable record values, and a fixed number of registers.
Each version contains only its currently live address-to-record bindings. All
branches of one MemoryArena share a monotonically increasing fresh-address
allocator; deleting a record never makes its address reusable.

A simulated record read, replacement, allocation, or deletion takes O(log(L+2))
time, where L is the live record count in that operation. Writes allocate
O(log(L+2)) AVL nodes. A copied AVL node shares its value by reference: a large
immutable matrix payload is NOT copied along the dictionary path. Clients must
not mutate a value after publishing it. Frozen dataclasses and tuples are used
in the tests.

The RAM analysis assumes an address fits in one word; hence word size must cover
all addresses allocated during the execution. Python integers themselves have
size-dependent costs. Dropping versions and garbage collection are not part of
the advertised dictionary-operation interface.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Generic, Iterator, TypeVar

V = TypeVar("V")


@dataclass(frozen=True, slots=True)
class _Node(Generic[V]):
    key: int
    value: V
    left: _Node[V] | None
    right: _Node[V] | None
    height: int
    size: int


def _height(node: _Node[Any] | None) -> int:
    return 0 if node is None else node.height


def _size(node: _Node[Any] | None) -> int:
    return 0 if node is None else node.size


@dataclass(frozen=True, slots=True)
class MapStep:
    operation: str
    live_before: int
    live_after: int
    height_before: int
    height_after: int
    node_allocations: int
    node_visits: int


@dataclass(slots=True)
class Statistics:
    """External instrumentation; changing counters does not change a version."""

    live_before: int = 0
    live_after: int = 0
    maximum_live: int = 0
    maximum_height: int = 0
    node_allocations: int = 0
    node_visits: int = 0
    rotations: int = 0
    map_operations: int = 0
    record_reads: int = 0
    record_writes: int = 0
    record_allocations: int = 0
    record_deletions: int = 0
    register_reads: int = 0
    register_writes: int = 0
    maximum_nodes_per_map_operation: int = 0
    maximum_visits_per_map_operation: int = 0
    trace_enabled: bool = False
    trace: list[MapStep] = field(default_factory=list)

    def report(self) -> dict[str, int]:
        return {
            name: getattr(self, name)
            for name in self.__dataclass_fields__
            if name not in {"trace_enabled", "trace"}
        }


def _make(
    key: int,
    value: V,
    left: _Node[V] | None,
    right: _Node[V] | None,
    stats: Statistics,
) -> _Node[V]:
    stats.node_allocations += 1
    return _Node(
        key, value, left, right,
        1 + max(_height(left), _height(right)),
        1 + _size(left) + _size(right),
    )


def _balance(
    key: int,
    value: V,
    left: _Node[V] | None,
    right: _Node[V] | None,
    stats: Statistics,
) -> _Node[V]:
    delta = _height(left) - _height(right)
    if delta > 1:
        assert left is not None
        if _height(left.left) >= _height(left.right):
            stats.rotations += 1
            new_right = _make(key, value, left.right, right, stats)
            return _make(left.key, left.value, left.left, new_right, stats)
        middle = left.right
        assert middle is not None
        stats.rotations += 2
        new_left = _make(left.key, left.value, left.left, middle.left, stats)
        new_right = _make(key, value, middle.right, right, stats)
        return _make(middle.key, middle.value, new_left, new_right, stats)
    if delta < -1:
        assert right is not None
        if _height(right.right) >= _height(right.left):
            stats.rotations += 1
            new_left = _make(key, value, left, right.left, stats)
            return _make(right.key, right.value, new_left, right.right, stats)
        middle = right.left
        assert middle is not None
        stats.rotations += 2
        new_left = _make(key, value, left, middle.left, stats)
        new_right = _make(right.key, right.value, middle.right, right.right, stats)
        return _make(middle.key, middle.value, new_left, new_right, stats)
    return _make(key, value, left, right, stats)


def _insert(node: _Node[V] | None, key: int, value: V, stats: Statistics) -> _Node[V]:
    if node is None:
        return _make(key, value, None, None, stats)
    stats.node_visits += 1
    if key < node.key:
        left = _insert(node.left, key, value, stats)
        return _balance(node.key, node.value, left, node.right, stats)
    if key > node.key:
        right = _insert(node.right, key, value, stats)
        return _balance(node.key, node.value, node.left, right, stats)
    raise KeyError(f"Address {key} is already live")


def _replace(node: _Node[V] | None, key: int, value: V, stats: Statistics) -> _Node[V]:
    if node is None:
        raise KeyError(f"Address {key} is not live")
    stats.node_visits += 1
    if key < node.key:
        left = _replace(node.left, key, value, stats)
        return _make(node.key, node.value, left, node.right, stats)
    if key > node.key:
        right = _replace(node.right, key, value, stats)
        return _make(node.key, node.value, node.left, right, stats)
    return _make(key, value, node.left, node.right, stats)


def _pop_min(node: _Node[V], stats: Statistics) -> tuple[int, V, _Node[V] | None]:
    stats.node_visits += 1
    if node.left is None:
        return node.key, node.value, node.right
    key, value, left = _pop_min(node.left, stats)
    return key, value, _balance(node.key, node.value, left, node.right, stats)


def _delete(node: _Node[V] | None, key: int, stats: Statistics) -> tuple[V, _Node[V] | None]:
    if node is None:
        raise KeyError(f"Address {key} is not live")
    stats.node_visits += 1
    if key < node.key:
        value, left = _delete(node.left, key, stats)
        return value, _balance(node.key, node.value, left, node.right, stats)
    if key > node.key:
        value, right = _delete(node.right, key, stats)
        return value, _balance(node.key, node.value, node.left, right, stats)
    if node.left is None:
        return node.value, node.right
    if node.right is None:
        return node.value, node.left
    successor_key, successor_value, right = _pop_min(node.right, stats)
    return node.value, _balance(successor_key, successor_value, node.left, right, stats)


def _read(node: _Node[V] | None, key: int, stats: Statistics | None = None) -> V:
    while node is not None:
        if stats is not None:
            stats.node_visits += 1
        if key == node.key:
            return node.value
        node = node.left if key < node.key else node.right
    raise KeyError(f"Address {key} is not live")


@dataclass(frozen=True, slots=True)
class MemoryVersion(Generic[V]):
    _owner: object = field(repr=False, compare=False)
    _root: _Node[V] | None = field(repr=False)
    registers: tuple[tuple[str, Any], ...] = ()
    partition: Any = None

    @property
    def live_count(self) -> int:
        return _size(self._root)

    @property
    def height(self) -> int:
        return _height(self._root)

    def read(self, address: int) -> V:
        """A pure lookup: no state, balancing, allocation, or counter changes."""
        return _read(self._root, address)

    def register(self, name: str) -> Any:
        for key, value in self.registers:
            if key == name:
                return value
        raise KeyError(name)

    def items(self) -> Iterator[tuple[int, V]]:
        stack: list[_Node[V]] = []
        node = self._root
        while node is not None or stack:
            while node is not None:
                stack.append(node)
                node = node.left
            node = stack.pop()
            yield node.key, node.value
            node = node.right


class MemoryArena(Generic[V]):
    """Shared address allocator; semantic memory lives in MemoryVersion objects."""

    def __init__(self) -> None:
        self._owner = object()
        self._next_address = 1

    @property
    def allocated_addresses(self) -> int:
        return self._next_address - 1

    def empty(self, *, partition: Any = None, **registers: Any) -> MemoryVersion[V]:
        return MemoryVersion(self._owner, None, tuple(sorted(registers.items())), partition)

    def begin(self, version: MemoryVersion[V], *, trace: bool = False) -> Transaction[V]:
        if version._owner is not self._owner:
            raise ValueError("Version belongs to another address arena")
        return Transaction(self, version, trace=trace)

    def _fresh_address(self) -> int:
        result = self._next_address
        self._next_address += 1
        return result


class Transaction(Generic[V]):
    """A private, one-use simulated execution beginning at any retained version.

    Mutations replace the transaction's immutable map root. finish() publishes a
    version; discard() publishes nothing. Neither operation changes the source
    version. A fixed register budget is required for O(1) begin/finish.
    """

    def __init__(self, arena: MemoryArena[V], source: MemoryVersion[V], *, trace: bool) -> None:
        self._arena = arena
        self._root = source._root
        self._registers = dict(source.registers)
        self.partition = source.partition
        self._closed = False
        self.stats = Statistics(
            live_before=source.live_count,
            live_after=source.live_count,
            maximum_live=source.live_count,
            maximum_height=source.height,
            trace_enabled=trace,
        )

    @property
    def live_count(self) -> int:
        self._ensure_open()
        return _size(self._root)

    @property
    def height(self) -> int:
        self._ensure_open()
        return _height(self._root)

    def _ensure_open(self) -> None:
        if self._closed:
            raise RuntimeError("Transaction has already finished or been discarded")

    def _before(self) -> tuple[int, int, int, int]:
        self._ensure_open()
        return (_size(self._root), _height(self._root), self.stats.node_allocations, self.stats.node_visits)

    def _after(self, operation: str, before: tuple[int, int, int, int]) -> None:
        live, height, nodes, visits = before
        step = MapStep(
            operation, live, _size(self._root), height, _height(self._root),
            self.stats.node_allocations - nodes, self.stats.node_visits - visits,
        )
        self.stats.map_operations += 1
        self.stats.live_after = step.live_after
        self.stats.maximum_live = max(self.stats.maximum_live, step.live_after)
        self.stats.maximum_height = max(self.stats.maximum_height, step.height_after)
        self.stats.maximum_nodes_per_map_operation = max(
            self.stats.maximum_nodes_per_map_operation, step.node_allocations
        )
        self.stats.maximum_visits_per_map_operation = max(
            self.stats.maximum_visits_per_map_operation, step.node_visits
        )
        if self.stats.trace_enabled:
            self.stats.trace.append(step)

    def allocate(self, value: V) -> int:
        before = self._before()
        address = self._arena._fresh_address()
        self._root = _insert(self._root, address, value, self.stats)
        self.stats.record_allocations += 1
        self._after("allocate", before)
        return address

    def read(self, address: int) -> V:
        before = self._before()
        self.stats.record_reads += 1
        try:
            return _read(self._root, address, self.stats)
        finally:
            self._after("read", before)

    def write(self, address: int, value: V) -> None:
        before = self._before()
        try:
            self._root = _replace(self._root, address, value, self.stats)
            self.stats.record_writes += 1
        finally:
            self._after("write", before)

    def delete(self, address: int) -> V:
        before = self._before()
        try:
            value, self._root = _delete(self._root, address, self.stats)
            self.stats.record_deletions += 1
            return value
        finally:
            self._after("delete", before)

    def get_register(self, name: str) -> Any:
        self._ensure_open()
        self.stats.register_reads += 1
        return self._registers[name]

    def set_register(self, name: str, value: Any) -> None:
        self._ensure_open()
        self.stats.register_writes += 1
        self._registers[name] = value

    def finish(self) -> MemoryVersion[V]:
        self._ensure_open()
        result = MemoryVersion(
            self._arena._owner, self._root, tuple(sorted(self._registers.items())), self.partition
        )
        self._closed = True
        return result

    def discard(self) -> None:
        self._ensure_open()
        self._closed = True
        self._root = None
        self._registers.clear()


def check_invariants(version: MemoryVersion[Any]) -> dict[str, int]:
    """Independently recompute order, height, size, and local AVL balance."""

    def walk(node: _Node[Any] | None, low: int | None, high: int | None) -> tuple[int, int]:
        if node is None:
            return 0, 0
        assert low is None or low < node.key
        assert high is None or node.key < high
        left_height, left_size = walk(node.left, low, node.key)
        right_height, right_size = walk(node.right, node.key, high)
        assert abs(left_height - right_height) <= 1
        height = 1 + max(left_height, right_height)
        size = 1 + left_size + right_size
        assert node.height == height
        assert node.size == size
        return height, size

    height, size = walk(version._root, None, None)
    # Minimum nodes for height h follow the Fibonacci-type AVL recurrence.
    minima = [0, 1]
    while len(minima) <= height:
        minima.append(1 + minima[-1] + minima[-2])
    assert size >= minima[height]
    return {"height": height, "live_count": size}
