"""Small mutable AVL ordered set; deterministic logarithmic operations."""
from __future__ import annotations
from dataclasses import dataclass


@dataclass(slots=True)
class _Node:
    key: int
    left: _Node | None = None
    right: _Node | None = None
    height: int = 1


def _h(t):
    return t.height if t else 0


def _pull(t):
    t.height = 1 + max(_h(t.left), _h(t.right))
    return t


def _left(t):
    u = t.right
    t.right = u.left
    u.left = _pull(t)
    return _pull(u)


def _right(t):
    u = t.left
    t.left = u.right
    u.right = _pull(t)
    return _pull(u)


def _balance(t):
    _pull(t)
    if _h(t.left) > _h(t.right) + 1:
        if _h(t.left.right) > _h(t.left.left):
            t.left = _left(t.left)
        return _right(t)
    if _h(t.right) > _h(t.left) + 1:
        if _h(t.right.left) > _h(t.right.right):
            t.right = _right(t.right)
        return _left(t)
    return t


class OrderedSet:
    def __init__(self):
        self.root = None
        self.size = 0
        self.comparisons = 0

    def add(self, key):
        def rec(t):
            if t is None:
                self.size += 1
                return _Node(key)
            self.comparisons += 1
            if key < t.key:
                t.left = rec(t.left)
            elif key > t.key:
                t.right = rec(t.right)
            else:
                return t
            return _balance(t)
        self.root = rec(self.root)

    def remove(self, key):
        def rec(t, k):
            if t is None:
                raise KeyError(k)
            self.comparisons += 1
            if k < t.key:
                t.left = rec(t.left, k)
            elif k > t.key:
                t.right = rec(t.right, k)
            else:
                if t.left is None:
                    return t.right
                if t.right is None:
                    return t.left
                u = t.right
                while u.left:
                    u = u.left
                t.key = u.key
                t.right = rec(t.right, u.key)
            return _balance(t)
        self.root = rec(self.root, key)
        self.size -= 1

    def predecessor(self, key):
        t, out = self.root, None
        while t:
            self.comparisons += 1
            if t.key < key:
                out, t = t.key, t.right
            else:
                t = t.left
        return out

    def successor(self, key):
        t, out = self.root, None
        while t:
            self.comparisons += 1
            if t.key > key:
                out, t = t.key, t.left
            else:
                t = t.right
        return out

    def keys(self):
        stack, t = [], self.root
        while stack or t:
            while t:
                stack.append(t)
                t = t.left
            t = stack.pop()
            yield t.key
            t = t.right

