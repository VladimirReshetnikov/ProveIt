"""Weighted rooted link-cut forest and dynamic functional graph.

All represented-tree edges point toward a root. One omitted outgoing edge
per cyclic component closes its cycle. Splay state is mutable and retained
between calls; this implementation is NOT a fully persistent backend.
"""
from __future__ import annotations
from dataclasses import dataclass


@dataclass(eq=False, slots=True)
class Node:
    label: int
    left: Node | None = None
    right: Node | None = None
    parent: Node | None = None
    weight: int = 0
    total: int = 0


class LinkCut:
    def __init__(self):
        self.rotations = 0
        self.accesses = 0
        self.selection_steps = 0

    @staticmethod
    def _pull(x):
        x.total = x.weight + (x.left.total if x.left else 0) + (x.right.total if x.right else 0)

    @staticmethod
    def _aux_root(x):
        return x.parent is None or (x.parent.left is not x and x.parent.right is not x)

    def _rotate(self, x):
        self.rotations += 1
        p, g = x.parent, x.parent.parent
        if not self._aux_root(p):
            if g.left is p:
                g.left = x
            else:
                g.right = x
        x.parent = g
        if p.left is x:
            p.left = x.right
            if x.right:
                x.right.parent = p
            x.right = p
        else:
            p.right = x.left
            if x.left:
                x.left.parent = p
            x.left = p
        p.parent = x
        self._pull(p)
        self._pull(x)

    def splay(self, x):
        while not self._aux_root(x):
            p = x.parent
            if not self._aux_root(p):
                g = p.parent
                if (g.left is p) == (p.left is x):
                    self._rotate(p)
                else:
                    self._rotate(x)
            self._rotate(x)

    def access(self, x):
        self.accesses += 1
        last, y = None, x
        while y:
            self.splay(y)
            y.right = last
            if last:
                last.parent = y
            self._pull(y)
            last, y = y, y.parent
        self.splay(x)
        return last

    def root(self, x):
        self.access(x)
        while x.left:
            x = x.left
        self.splay(x)
        return x

    def distance(self, x):
        self.access(x)
        return x.total

    def link_root(self, x, parent, weight):
        assert weight > 0
        self.access(x)
        assert x.left is None and x.parent is None
        x.weight = weight
        self._pull(x)
        x.parent = parent

    def cut_parent(self, x):
        self.access(x)
        assert x.left is not None
        x.left.parent = None
        x.left = None
        x.weight = 0
        self._pull(x)

    def lca(self, x, y):
        self.access(x)
        return self.access(y)

    def ascend(self, x, distance):
        """Return (arc-tail, offset) for 0 <= distance <= root distance.

        Offset zero denotes an exact vertex; a positive offset lies strictly
        inside the returned vertex's outgoing represented-tree edge.
        """
        self.access(x)
        assert 0 <= distance <= x.total
        if distance == x.total:
            while x.left:
                x = x.left
            self.splay(x)
            return x.label, 0
        cur, remaining = x, distance
        while cur:
            self.selection_steps += 1
            right = cur.right.total if cur.right else 0
            if remaining < right:
                cur = cur.right
                continue
            remaining -= right
            if remaining < cur.weight:
                self.splay(cur)
                return cur.label, remaining
            remaining -= cur.weight
            cur = cur.left
        raise AssertionError("weighted selection exhausted the path")


class FunctionalKernel:
    """Dynamic positive-integer-weight functional graph; missing arcs allowed
    only transiently during updates. Dictionaries hold only live vertices.
    """
    def __init__(self):
        self.tree = LinkCut()
        self.nodes = {}
        self.out = {}
        self.extra = {}
        self.arc_changes = 0
        self.nodes_added = 0
        self.nodes_removed = 0
        self.peak_nodes = 0

    def add_node(self, v):
        assert v not in self.nodes
        self.nodes[v] = Node(v)
        self.nodes_added += 1
        self.peak_nodes = max(self.peak_nodes, len(self.nodes))

    def remove_node(self, v):
        """Remove a truly isolated vertex. The caller must remove EVERY
        incident represented/omitted arc first. Local auxiliary-pointer
        assertions do not by themselves detect nonpreferred in-edges.
        """
        assert v not in self.out
        x = self.nodes[v]
        self.tree.access(x)
        assert x.left is None and x.right is None and x.parent is None
        assert v not in self.extra
        del self.nodes[v]
        self.nodes_removed += 1

    def set_arc(self, u, v=None, weight=0):
        new = None if v is None else (v, weight)
        old = self.out.get(u)
        if old == new:
            return
        self.arc_changes += 1
        tr, x = self.tree, self.nodes[u]
        if old is not None:
            root = tr.root(x)
            r = root.label
            closure = self.extra.get(r)
            if root is x:
                assert closure == old
                del self.extra[r]
            else:
                tr.cut_parent(x)
                if closure and tr.root(self.nodes[closure[0]]) is x:
                    del self.extra[r]
                    tr.link_root(root, self.nodes[closure[0]], closure[1])
            del self.out[u]
        if new is not None:
            assert weight > 0 and v in self.nodes
            assert tr.root(x) is x and u not in self.extra
            target = self.nodes[v]
            if tr.root(target) is x:
                self.extra[u] = new
            else:
                tr.link_root(x, target, weight)
            self.out[u] = new

    def jump(self, v, steps):
        assert steps >= 0
        tr, x = self.tree, self.nodes[v]
        root = tr.root(x)
        distance = tr.distance(x)
        if steps < distance:
            return tr.ascend(x, steps)
        steps -= distance
        s, weight = self.extra[root.label]
        target = self.nodes[s]
        cycle_length = weight + tr.distance(target)
        steps %= cycle_length
        if steps < weight:
            return root.label, steps
        return tr.ascend(target, steps - weight)

    def orbit(self, v):
        """Return (tail length, cycle length, first cycle vertex)."""
        tr, x = self.tree, self.nodes[v]
        root = tr.root(x)
        s, weight = self.extra[root.label]
        target = self.nodes[s]
        entry = tr.lca(x, target)
        tail = tr.distance(x) - tr.distance(entry)
        cycle = weight + tr.distance(target)
        return tail, cycle, entry.label

    def first_hit(self, u, v):
        tr, x, y = self.tree, self.nodes[u], self.nodes[v]
        root = tr.root(x)
        if tr.root(y) is not root:
            return None
        dx, dy = tr.distance(x), tr.distance(y)
        if tr.lca(x, y) is y:
            return dx - dy
        s, weight = self.extra[root.label]
        target = self.nodes[s]
        if tr.lca(target, y) is y:
            return dx + weight + tr.distance(target) - dy
        return None

    def counters(self):
        return {
            "rotations": self.tree.rotations,
            "accesses": self.tree.accesses,
            "selection_steps": self.tree.selection_steps,
            "arc_changes": self.arc_changes,
            "nodes_added": self.nodes_added,
            "nodes_removed": self.nodes_removed,
            "live_nodes": len(self.nodes),
            "peak_nodes": self.peak_nodes,
        }

