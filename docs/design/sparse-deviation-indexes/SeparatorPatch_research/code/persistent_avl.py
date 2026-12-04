"""Small immutable AVL map for sparse edge overrides.

Every successful edit copies O(log(k+2)) immutable nodes. Reads and edits of
any retained root are supported. This module is deliberately independent of
the optimized path-specialization's augmented gap tree.
"""

from dataclasses import dataclass
from typing import Iterator


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    value: int | float
    left: "Node | None" = None
    right: "Node | None" = None
    height: int = 1
    size: int = 1


def _height(node: Node | None) -> int:
    return node.height if node else 0


def _size(node: Node | None) -> int:
    return node.size if node else 0


def _make(key: int, value: int | float, left: Node | None, right: Node | None) -> Node:
    return Node(key, value, left, right, 1 + max(_height(left), _height(right)),
                1 + _size(left) + _size(right))


def _rotate_left(node: Node) -> Node:
    right = node.right
    assert right is not None
    return _make(right.key, right.value,
                 _make(node.key, node.value, node.left, right.left), right.right)


def _rotate_right(node: Node) -> Node:
    left = node.left
    assert left is not None
    return _make(left.key, left.value, left.left,
                 _make(node.key, node.value, left.right, node.right))


def _balance(node: Node) -> Node:
    difference = _height(node.left) - _height(node.right)
    if difference > 1:
        assert node.left is not None
        if _height(node.left.left) < _height(node.left.right):
            node = _make(node.key, node.value, _rotate_left(node.left), node.right)
        return _rotate_right(node)
    if difference < -1:
        assert node.right is not None
        if _height(node.right.right) < _height(node.right.left):
            node = _make(node.key, node.value, node.left, _rotate_right(node.right))
        return _rotate_left(node)
    return node


def _put(node: Node | None, key: int, value: int | float) -> Node:
    if node is None:
        return Node(key, value)
    if key == node.key:
        return node if value == node.value else _make(key, value, node.left, node.right)
    if key < node.key:
        child = _put(node.left, key, value)
        return node if child is node.left else _balance(_make(node.key, node.value, child, node.right))
    child = _put(node.right, key, value)
    return node if child is node.right else _balance(_make(node.key, node.value, node.left, child))


def _remove(node: Node | None, key: int) -> Node | None:
    if node is None:
        return None
    if key < node.key:
        child = _remove(node.left, key)
        return node if child is node.left else _balance(_make(node.key, node.value, child, node.right))
    if key > node.key:
        child = _remove(node.right, key)
        return node if child is node.right else _balance(_make(node.key, node.value, node.left, child))
    if node.left is None:
        return node.right
    if node.right is None:
        return node.left
    successor = node.right
    while successor.left is not None:
        successor = successor.left
    return _balance(_make(successor.key, successor.value, node.left,
                          _remove(node.right, successor.key)))


@dataclass(frozen=True, slots=True)
class PersistentMap:
    root: Node | None = None

    def __len__(self) -> int:
        return _size(self.root)

    def get(self, key: int, default=None):
        node = self.root
        while node is not None:
            if key == node.key:
                return node.value
            node = node.left if key < node.key else node.right
        return default

    def set(self, key: int, value: int | float) -> "PersistentMap":
        root = _put(self.root, key, value)
        return self if root is self.root else PersistentMap(root)

    def delete(self, key: int) -> "PersistentMap":
        root = _remove(self.root, key)
        return self if root is self.root else PersistentMap(root)

    def items(self) -> Iterator[tuple[int, int | float]]:
        stack: list[Node] = []
        node = self.root
        while stack or node is not None:
            while node is not None:
                stack.append(node)
                node = node.left
            node = stack.pop()
            yield node.key, node.value
            node = node.right

    def validate(self) -> None:
        def visit(node: Node | None, low, high) -> tuple[int, int]:
            if node is None:
                return 0, 0
            assert low is None or low < node.key
            assert high is None or node.key < high
            lh, ls = visit(node.left, low, node.key)
            rh, rs = visit(node.right, node.key, high)
            assert abs(lh - rh) <= 1
            assert node.height == 1 + max(lh, rh)
            assert node.size == 1 + ls + rs
            return node.height, node.size
        visit(self.root, None, None)
