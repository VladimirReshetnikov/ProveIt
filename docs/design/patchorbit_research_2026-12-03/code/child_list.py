"""Child lists with constant-work first/only-child access.

Iteration starts at the head, never by scanning a sparse hash table. The
entry lookup dictionary is an ordinary Python implementation convenience;
the theoretical structure stores each child's own intrusive list handle.
"""
from dataclasses import dataclass


@dataclass(slots=True)
class _Entry:
    value: int
    prev: object = None
    next: object = None


class ChildList:
    __slots__ = ("head", "entries")

    def __init__(self):
        self.head = None
        self.entries = {}

    def __len__(self):
        return len(self.entries)

    def __contains__(self, value):
        return value in self.entries

    def add(self, value):
        assert value not in self.entries
        entry = _Entry(value, None, self.head)
        if self.head is not None:
            self.head.prev = entry
        self.head = entry
        self.entries[value] = entry

    def remove(self, value):
        entry = self.entries.pop(value)
        if entry.prev is None:
            self.head = entry.next
        else:
            entry.prev.next = entry.next
        if entry.next is not None:
            entry.next.prev = entry.prev
        entry.prev = entry.next = None

    def first(self):
        return None if self.head is None else self.head.value

    def __iter__(self):
        entry = self.head
        while entry is not None:
            yield entry.value
            entry = entry.next
