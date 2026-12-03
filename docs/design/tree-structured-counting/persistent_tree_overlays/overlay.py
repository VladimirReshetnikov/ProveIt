"""Persistent binary-spin trees and temporary overlay edges, using only Python 3.

A matrix is a pair of rows. Its first index is the state of the first listed
endpoint. SpinTree.base is the initial version. set_vertex and set_edge return
a new version. kernel(version, terminals) returns a small pairwise tree on
original vertex labels. Kernel.partition accepts any additional factors among
those labels. SpinTree.partition extracts the necessary kernel automatically.
The reference solver enumerates a vertex cover of the overlay edges.
"""
from dataclasses import dataclass
from itertools import product
from operator import index


_IDENTITY = ((1, 0), (0, 1))
_ONES = (1, 1)
_FREE_EDGE = ((1, 1), (1, 1))


def _reduce(a, modulus):
    return a if modulus is None else a % modulus


def _vector(a, modulus):
    a, b = a
    return _reduce(index(a), modulus), _reduce(index(b), modulus)


def _matrix(a, modulus):
    first, second = a
    return _vector(first, modulus), _vector(second, modulus)


def _transpose(a):
    return ((a[0][0], a[1][0]), (a[0][1], a[1][1]))


def _multiply(a, b, modulus):
    (p, q), (r, s) = a
    (t, u), (v, w) = b
    return ((_reduce(p*t + q*v, modulus), _reduce(p*u + q*w, modulus)),
            (_reduce(r*t + s*v, modulus), _reduce(r*u + s*w, modulus)))


def _apply(a, x, modulus):
    return tuple(_reduce(row[0]*x[0] + row[1]*x[1], modulus) for row in a)


def _scale_rows(a, weights, modulus):
    return tuple(tuple(_reduce(x*w, modulus) for x in row)
                 for row, w in zip(a, weights))


def _pointwise(a, b, modulus):
    return _reduce(a[0]*b[0], modulus), _reduce(a[1]*b[1], modulus)


@dataclass(frozen=True)
class _Leaf:
    unary: tuple
    incoming: tuple
    aggregate: tuple


@dataclass(frozen=True)
class _Branch:
    left: object
    right: object
    aggregate: tuple


def _join(left, right, modulus):
    return _Branch(left, right, _multiply(left.aggregate, right.aggregate, modulus))


def _build(items, lo, hi, modulus):
    if hi - lo == 1:
        return items[lo]
    mid = (lo + hi) // 2
    return _join(_build(items, lo, mid, modulus),
                 _build(items, mid, hi, modulus), modulus)


def _get(node, lo, hi, i):
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if i < mid:
            node, hi = node.left, mid
        else:
            node, lo = node.right, mid
    return node


def _set(node, lo, hi, i, value, modulus):
    if hi - lo == 1:
        return value
    mid = (lo + hi) // 2
    if i < mid:
        left = _set(node.left, lo, mid, i, value, modulus)
        return _join(left, node.right, modulus)
    right = _set(node.right, mid, hi, i, value, modulus)
    return _join(node.left, right, modulus)


def _fold(node, lo, hi, start, stop, modulus):
    if start <= lo and hi <= stop:
        return node.aggregate
    mid = (lo + hi) // 2
    if stop <= mid:
        return _fold(node.left, lo, mid, start, stop, modulus)
    if start >= mid:
        return _fold(node.right, mid, hi, start, stop, modulus)
    return _multiply(_fold(node.left, lo, mid, start, stop, modulus),
                     _fold(node.right, mid, hi, start, stop, modulus), modulus)


@dataclass(frozen=True)
class Version:
    """Opaque immutable handle, valid with the SpinTree that produced it."""
    owner: object
    root: object


@dataclass(frozen=True)
class Kernel:
    """Root-first vertices, aligned unary pairs, and (parent, child, matrix) edges."""
    vertices: tuple
    unaries: tuple
    edges: tuple
    modulus: object

    def dense_instance(self, extra_edges=()):
        """Return (unaries, edges) with labels 0..len(vertices)-1 for a solver."""
        slots = {v: i for i, v in enumerate(self.vertices)}
        edges = [(slots[v], slots[w], f) for v, w, f in self.edges]
        for v, w, matrix in extra_edges:
            if v not in slots or w not in slots:
                raise ValueError("overlay endpoint outside kernel")
            edges.append((slots[v], slots[w], _matrix(matrix, self.modulus)))
        return self.unaries, tuple(edges)

    def partition(self, extra_edges=()):
        """Sum all binary assignments with the extra edge factors applied."""
        slots = {v: i for i, v in enumerate(self.vertices)}
        tree_edges = [(slots[v], slots[w], f) for v, w, f in self.edges]
        unary = list(self.unaries)
        overlay = []
        cover = set()
        for v, w, matrix in extra_edges:
            if v not in slots or w not in slots:
                raise ValueError("overlay endpoint outside kernel")
            i, j = slots[v], slots[w]
            f = _matrix(matrix, self.modulus)
            if i == j:
                unary[i] = _pointwise(unary[i], (f[0][0], f[1][1]), self.modulus)
            else:
                cover.add(i)
                overlay.append((i, j, f))
        cover = sorted(cover)
        total = 0
        for states in product((0, 1), repeat=len(cover)):
            fixed = dict(zip(cover, states))
            weights = list(unary)
            for i, s in fixed.items():
                weights[i] = (0, weights[i][1]) if s else (weights[i][0], 0)
            for i, j, f in overlay:
                weights[j] = _pointwise(weights[j], f[fixed[i]], self.modulus)
            # Edges are emitted in child preorder. Reversing them gives postorder.
            for i, j, f in reversed(tree_edges):
                msg = _apply(f, weights[j], self.modulus)
                weights[i] = _pointwise(weights[i], msg, self.modulus)
            total = _reduce(total + sum(weights[0]), self.modulus)
        return total


class SpinTree:
    """Fixed degree-three tree, with fully persistent unary and edge assignments.

    Vertices are 0..n-1. edges lists unordered topology pairs in the orientation
    of each input matrix. set_edge uses the original zero-based edge number.
    Edge entries default to one, as do the unary entries. The default modulus
    is 101; modulus=None selects integer arithmetic with operand-dependent cost.
    """
    def __init__(self, n, edges, vertex_factors=None, edge_factors=None, modulus=101):
        n = index(n)
        edges = [tuple(edge) for edge in edges]
        if n <= 0 or len(edges) != n - 1:
            raise ValueError("expected a nonempty tree with n-1 edges")
        if modulus is not None:
            modulus = index(modulus)
            if modulus < 2:
                raise ValueError("modulus must be at least two")
        self.n, self.modulus = n, modulus
        unaries = ([_ONES]*n if vertex_factors is None else
                   [_vector(a, modulus) for a in vertex_factors])
        matrices = ([_FREE_EDGE]*(n-1) if edge_factors is None else
                    [_matrix(a, modulus) for a in edge_factors])
        if len(unaries) != n or len(matrices) != n-1:
            raise ValueError("factor count does not match tree")
        adjacent = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            self._check_vertex(u)
            self._check_vertex(v)
            if u == v:
                raise ValueError("tree contains a loop")
            adjacent[u].append((v, i))
            adjacent[v].append((u, i))
        if any(len(row) > 3 for row in adjacent):
            raise ValueError("base tree degree exceeds three")

        self.parent = [-2]*n
        self.parent[0] = -1
        self.depth = [0]*n
        self.children = [[] for _ in range(n)]
        self.edge_child = [None]*(n-1)
        self.edge_reversed = [False]*(n-1)
        incoming = [_IDENTITY]*n
        order = [0]
        for u in order:
            for v, i in adjacent[u]:
                if v == self.parent[u]:
                    continue
                if self.parent[v] != -2:
                    raise ValueError("tree contains a cycle")
                self.children[u].append(v)
                self.parent[v], self.depth[v] = u, self.depth[u]+1
                reverse = edges[i][0] != u
                self.edge_child[i], self.edge_reversed[i] = v, reverse
                incoming[v] = _transpose(matrices[i]) if reverse else matrices[i]
                order.append(v)
        if len(order) != n:
            raise ValueError("tree is disconnected")
        self.size = [1]*n
        self.heavy = [-1]*n
        leaves = [None]*n
        subtree = [None]*n
        for u in reversed(order):
            children = self.children[u]
            self.size[u] += sum(self.size[c] for c in children)
            h = max(children, key=self.size.__getitem__) if children else -1
            self.heavy[u] = h
            g = unaries[u]
            for c in children:
                if c != h:
                    g = _pointwise(g, _apply(incoming[c], subtree[c], modulus), modulus)
            transfer = _scale_rows(incoming[h] if h >= 0 else _IDENTITY, g, modulus)
            leaves[u] = _Leaf(unaries[u], incoming[u], transfer)
            subtree[u] = _apply(transfer, subtree[h] if h >= 0 else _ONES, modulus)

        self.pos, self.head, self.tail = [0]*n, [0]*n, [0]*n
        self.at = []
        todo = [(0, 0)]
        while todo:
            u, head = todo.pop()
            self.pos[u], self.head[u] = len(self.at), head
            self.at.append(u)
            self.tail[head] = len(self.at)  # exclusive end of this heavy chain
            h = self.heavy[u]
            for c in reversed(self.children[u]):
                if c != h:
                    todo.append((c, c))
            if h >= 0:
                todo.append((h, head))
        self.base = Version(self, _build([leaves[u] for u in self.at], 0, n, modulus))

    def _check_vertex(self, v):
        if not 0 <= index(v) < self.n:
            raise ValueError("vertex out of range")

    def _root(self, version):
        if not isinstance(version, Version) or version.owner is not self:
            raise ValueError("version belongs to a different tree")
        return version.root

    def _leaf(self, root, v):
        return _get(root, 0, self.n, self.pos[v])

    def _replace(self, root, v, leaf):
        return _set(root, 0, self.n, self.pos[v], leaf, self.modulus)

    def _product(self, root, start, stop):
        if start == stop:
            return _IDENTITY
        return _fold(root, 0, self.n, start, stop, self.modulus)

    def _subtree(self, root, v):
        mat = self._product(root, self.pos[v], self.tail[self.head[v]])
        return _apply(mat, _ONES, self.modulus)

    def _side_weight(self, root, v, excluded_children):
        weights = self._leaf(root, v).unary
        for c in self.children[v]:
            if c not in excluded_children:
                message = _apply(self._leaf(root, c).incoming, self._subtree(root, c),
                                 self.modulus)
                weights = _pointwise(weights, message, self.modulus)
        return weights

    def _propagate(self, root, v):
        while v >= 0:
            leaf = self._leaf(root, v)
            h = self.heavy[v]
            weights = self._side_weight(root, v, (h,))
            edge = self._leaf(root, h).incoming if h >= 0 else _IDENTITY
            mat = _scale_rows(edge, weights, self.modulus)
            root = self._replace(root, v, _Leaf(leaf.unary, leaf.incoming, mat))
            v = self.parent[self.head[v]]
        return Version(self, root)

    def set_vertex(self, version, v, factor):
        self._check_vertex(v)
        root = self._root(version)
        leaf = self._leaf(root, v)
        new = _Leaf(_vector(factor, self.modulus), leaf.incoming, leaf.aggregate)
        return self._propagate(self._replace(root, v, new), v)

    def set_edge(self, version, edge_index, factor):
        root = self._root(version)
        i = index(edge_index)
        if not 0 <= i < self.n - 1:
            raise ValueError("edge number out of range")
        v = self.edge_child[i]
        matrix = _matrix(factor, self.modulus)
        if self.edge_reversed[i]:
            matrix = _transpose(matrix)
        leaf = self._leaf(root, v)
        root = self._replace(root, v, _Leaf(leaf.unary, matrix, leaf.aggregate))
        return self._propagate(root, self.parent[v])

    def _ancestor(self, u, v):
        return self.pos[u] <= self.pos[v] < self.pos[u]+self.size[u]

    def _lca(self, u, v):
        while self.head[u] != self.head[v]:
            if self.depth[self.head[u]] < self.depth[self.head[v]]:
                u, v = v, u
            u = self.parent[self.head[u]]
        return u if self.depth[u] <= self.depth[v] else v

    def _first_child(self, u, v):
        return next(c for c in self.children[u] if self._ancestor(c, v))

    def _path_matrix(self, root, u, v, first):
        # u's unary is separate. The first tree edge starts the transfer.
        mat = self._leaf(root, first).incoming
        segments = []
        end = v
        while self.head[end] != self.head[first]:
            head = self.head[end]
            segments.append((head, end))
            end = self.parent[head]
        segments.append((first, end))
        segments.reverse()
        for j, (start, stop) in enumerate(segments):
            # Interior departure matrices for heavy edges start..stop.
            run = self._product(root, self.pos[start], self.pos[stop])
            mat = _multiply(mat, run, self.modulus)
            if j + 1 < len(segments):
                nxt = segments[j+1][0]
                side = self._side_weight(root, stop, (nxt,))
                turn = _scale_rows(self._leaf(root, nxt).incoming, side, self.modulus)
                mat = _multiply(mat, turn, self.modulus)
        return mat

    def kernel(self, version, terminals):
        """Contract all other vertices into a tree on terminals and junctions."""
        root = self._root(version)
        terminals = set(terminals)
        for v in terminals:
            self._check_vertex(v)
        terminals.add(0)
        ordered = sorted(terminals, key=self.pos.__getitem__)
        closure = terminals | {self._lca(x, y) for x, y in zip(ordered, ordered[1:])}
        vertices = tuple(sorted(closure, key=self.pos.__getitem__))
        aligned = {v: [] for v in vertices}
        stack, edges = [], []
        for v in vertices:
            while stack and not self._ancestor(stack[-1], v):
                stack.pop()
            if stack:
                u = stack[-1]
                first = self._first_child(u, v)
                aligned[u].append(first)
                edges.append((u, v, self._path_matrix(root, u, v, first)))
            stack.append(v)
        factors = tuple(self._side_weight(root, v, aligned[v]) for v in vertices)
        return Kernel(vertices, factors, tuple(edges), self.modulus)

    def partition(self, version, extra_edges=()):
        """Evaluate one temporary overlay, preserving the base version."""
        extra_edges = tuple(extra_edges)
        terminals = {v for u, w, _ in extra_edges for v in (u, w)}
        return self.kernel(version, terminals).partition(extra_edges)
