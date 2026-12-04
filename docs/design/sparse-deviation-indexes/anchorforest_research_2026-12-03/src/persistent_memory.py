"""A fully persistent live-record memory adapter over immutable AVL maps.

An address is meaningful together with its Memory version.  Different branches
may allocate the same numeric address and store different records there.  This
adapter supplies no operation for merging address spaces.

Records contain at most MAX_RECORD_WORDS immutable integer/None fields.  A
client must route *every* mutable-record read and write through its Memory;
following Python object references to an old record is not a valid substitute.
Integer fields may encode other logical addresses or identifiers for immutable
payloads.  The adapter does not interpret those fields or detect dangling
logical addresses.  retire() removes a record only from the new version.

Each operation takes O(log(L+2)) AVL work when L records are live.  The
allocator header is monotone along a branch, so its numeric magnitude can
depend on historical allocations; dictionary height depends only on live
records.  The word-RAM analysis assumes those addresses fit in an address word.
Python integers retain exact semantics but do not imply a fixed bit-cost bound.

This is executable evidence for the address-indirection adapter, not a dynamic
top-tree implementation or an integration of the adapter with AnchorForest.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from anchorforest import (_Node, _Counter, _MISSING, _check_avl, _delete,
                          _height, _items, _set, _size)

MAX_RECORD_WORDS = 8
Record = tuple[Optional[int], ...]


def _record(value: Record) -> Record:
    if not isinstance(value, tuple):
        raise TypeError("a record must be an immutable tuple")
    if len(value) > MAX_RECORD_WORDS:
        raise ValueError(f"a record may contain at most {MAX_RECORD_WORDS} words")
    if any(x is not None and not isinstance(x, int) for x in value):
        raise TypeError("record words must be integers or None")
    return value


def _address(address: int) -> None:
    if not isinstance(address, int) or address < 0:
        raise ValueError("an address must be a nonnegative integer")


def _lookup(root: Optional[_Node], address: int) -> tuple[object, int]:
    _address(address)
    probes = 0
    while root is not None:
        probes += 1
        if address < root.key:
            root = root.left
        elif root.key < address:
            root = root.right
        else:
            return root.value, probes
    return _MISSING, probes


@dataclass(frozen=True, slots=True)
class MemoryStats:
    lookup_probes: int = 0
    allocated_avl_nodes: int = 0
    rotations: int = 0
    live_records: int = 0
    map_height: int = 0


@dataclass(frozen=True, slots=True)
class ReadResult:
    record: Record
    probes: int


@dataclass(frozen=True, slots=True)
class Memory:
    _root: Optional[_Node] = None
    next_address: int = 0
    last_stats: MemoryStats = MemoryStats()

    @property
    def alive_count(self) -> int:
        return _size(self._root)

    @property
    def height(self) -> int:
        return _height(self._root)

    def fork(self) -> Memory:
        return self

    def contains(self, address: int) -> bool:
        return _lookup(self._root, address)[0] is not _MISSING

    def read_with_stats(self, address: int) -> ReadResult:
        value, probes = _lookup(self._root, address)
        if value is _MISSING:
            raise KeyError(address)
        return ReadResult(value, probes)

    def read(self, address: int) -> Record:
        return self.read_with_stats(address).record

    @staticmethod
    def _finish(root: Optional[_Node], next_address: int,
                c: _Counter, probes: int = 0) -> Memory:
        return Memory(root, next_address, MemoryStats(
            probes, c.avl_nodes, c.rotations, _size(root), _height(root)))

    def allocate(self, record: Record) -> tuple[Memory, int]:
        record = _record(record)
        address = self.next_address
        c = _Counter()
        root = _set(self._root, address, record, c)
        return self._finish(root, address+1, c), address

    def write(self, address: int, record: Record) -> Memory:
        record = _record(record)
        old, probes = _lookup(self._root, address)
        if old is _MISSING:
            raise KeyError(address)
        c = _Counter()
        root = _set(self._root, address, record, c)
        return self._finish(root, self.next_address, c, probes)

    def retire(self, address: int) -> Memory:
        old, probes = _lookup(self._root, address)
        if old is _MISSING:
            raise KeyError(address)
        c = _Counter()
        root = _delete(self._root, address, c)
        return self._finish(root, self.next_address, c, probes)

    def records(self) -> tuple[tuple[int, Record], ...]:
        """Export live records for debugging; this operation is O(L)."""
        return tuple(_items(self._root))

    def assert_invariants(self) -> None:
        _check_avl(self._root)
        assert self.next_address >= 0
        for address, record in _items(self._root):
            assert 0 <= address < self.next_address
            _record(record)


__all__ = ["Memory", "MemoryStats", "ReadResult", "MAX_RECORD_WORDS"]
