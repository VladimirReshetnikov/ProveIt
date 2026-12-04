"""PatchOrbit: online sparse rewiring of a fixed functional graph.

The implemented dynamic-tree backend is amortized and mutable. The paper's
worst-case top-tree and fully persistent instantiations are separate proved
constructions, not guarantees supplied by this Python implementation.
"""
from __future__ import annotations
from base_graph import BaseGraph
from ordered import OrderedSet
from link_cut import FunctionalKernel
from child_list import ChildList


class PatchOrbit:
    def __init__(self, baseline):
        self.base = baseline if isinstance(baseline, BaseGraph) else BaseGraph(baseline)
        self.patches = {}
        self.refs = {}
        self.active = {}
        self.parent = {}
        self.children = {}
        self.order = OrderedSet()
        self.by_tin = {}
        self.kernel = FunctionalKernel()
        self.operations = 0
        self.max_edit_arc_changes = 0

    @property
    def support(self):
        return len(self.patches)

    def _check(self, v):
        if not isinstance(v, int) or not 0 <= v < self.base.n:
            raise ValueError("vertex must lie in [0,n)")

    def _add_vertex(self, v, parent):
        assert v not in self.parent
        self.parent[v] = parent
        self.children[v] = ChildList()
        if parent is not None:
            self.children[parent].add(v)
        self.order.add(self.base.tin[v])
        self.by_tin[self.base.tin[v]] = v
        self.kernel.add_node(v)
        if parent is not None:
            self._refresh_arc(v)

    def _refresh_arc(self, v):
        if v in self.patches:
            self.kernel.set_arc(v, self.patches[v], 1)
        elif self.parent[v] is None:
            r = self.base.root[v]
            self.kernel.set_arc(v, self.base.cycle_head[r], 1)
        else:
            p = self.parent[v]
            self.kernel.set_arc(v, p, self.base.depth[v] - self.base.depth[p])

    def _change_parent(self, v, parent):
        old = self.parent[v]
        if old == parent:
            return
        if old is not None:
            self.children[old].remove(v)
        self.parent[v] = parent
        if parent is not None:
            self.children[parent].add(v)
        self._refresh_arc(v)

    def _activate(self, r):
        self._add_vertex(r, None)
        s = self.base.cycle_head[r]
        if s != r:
            self._add_vertex(s, r)
        self._refresh_arc(r)
        self.active[r] = 0

    def _deactivate(self, r):
        s = self.base.cycle_head[r]
        vertices = [r] if s == r else [s, r]
        assert len(self.children[r]) == (0 if s == r else 1)
        for v in vertices:
            self.kernel.set_arc(v)
        for v in vertices:
            self.kernel.remove_node(v)
            self.order.remove(self.base.tin[v])
            del self.by_tin[self.base.tin[v]]
            del self.parent[v], self.children[v]
        del self.active[r]

    def _neighbor(self, v, successor=False):
        method = self.order.successor if successor else self.order.predecessor
        key = method(self.base.tin[v])
        if key is None:
            return None
        u = self.by_tin[key]
        return u if self.base.root[u] == self.base.root[v] else None

    def _split_at(self, v):
        """Insert an absent ancestor above the unique retained child below it."""
        child = self._neighbor(v, successor=True)
        assert child is not None and self.base.is_ancestor(v, child)
        p = self.parent[child]
        assert p is not None and self.base.is_ancestor(p, v)
        self._add_vertex(v, p)
        self._change_parent(child, v)

    def _insert_terminal(self, v):
        if v in self.parent:
            return
        adjacent = [self._neighbor(v), self._neighbor(v, successor=True)]
        ancestors = [self.base.lca(v, u) for u in adjacent if u is not None]
        assert ancestors
        p = max(ancestors, key=lambda u: self.base.depth[u])
        if p not in self.parent:
            self._split_at(p)
        if p != v:
            self._add_vertex(v, p)

    def _protected(self, v):
        r = self.base.root[v]
        return v == r or v == self.base.cycle_head[r] or self.refs.get(v, 0) > 0

    def _prune(self, v):
        while v is not None and v in self.parent:
            if self._protected(v) or len(self.children[v]) >= 2:
                return
            p = self.parent[v]
            child = self.children[v].first()
            self.kernel.set_arc(v)
            if child is not None:
                self._change_parent(child, p)
            if p is not None:
                self.children[p].remove(v)
            self.kernel.remove_node(v)
            self.order.remove(self.base.tin[v])
            del self.by_tin[self.base.tin[v]]
            del self.parent[v], self.children[v]
            v = p

    def _acquire(self, v):
        r = self.base.root[v]
        if r not in self.active:
            self._activate(r)
        self.active[r] += 1
        self.refs[v] = self.refs.get(v, 0) + 1
        self._insert_terminal(v)

    def _release(self, v):
        r = self.base.root[v]
        self.refs[v] -= 1
        if not self.refs[v]:
            del self.refs[v]
            self._prune(v)
        self.active[r] -= 1
        if not self.active[r]:
            self._deactivate(r)

    def successor(self, v):
        self._check(v)
        return self.patches.get(v, self.base.successor[v])

    def set_successor(self, u, v):
        self._check(u)
        self._check(v)
        self.operations += 1
        before = self.kernel.arc_changes
        old = self.patches.get(u)
        if v == self.base.successor[u]:
            if old is not None:
                del self.patches[u]
                self._refresh_arc(u)
                self._release(old)
                self._release(u)
        elif old != v:
            if old is None:
                self._acquire(u)
            self._acquire(v)
            self.patches[u] = v
            self._refresh_arc(u)
            if old is not None:
                self._release(old)
        self.max_edit_arc_changes = max(self.max_edit_arc_changes, self.kernel.arc_changes - before)

    def restore(self, u):
        self._check(u)
        self.set_successor(u, self.base.successor[u])

    def jump(self, v, steps):
        self._check(v)
        if not isinstance(steps, int) or steps < 0:
            raise ValueError("steps must be a nonnegative integer")
        self.operations += 1
        if steps == 0:
            return v
        self._acquire(v)
        try:
            tail, offset = self.kernel.jump(v, steps)
            return self.base.jump(tail, offset) if offset else tail
        finally:
            self._release(v)

    def orbit(self, v):
        """(steps to first cycle vertex, period, first cycle vertex)."""
        self._check(v)
        self.operations += 1
        self._acquire(v)
        try:
            return self.kernel.orbit(v)
        finally:
            self._release(v)

    def first_hit(self, u, v):
        self._check(u)
        self._check(v)
        self.operations += 1
        self._acquire(u)
        self._acquire(v)
        try:
            return self.kernel.first_hit(u, v)
        finally:
            self._release(v)
            self._release(u)

    def counters(self):
        return dict(self.kernel.counters(), avl_comparisons=self.order.comparisons,
                    operations=self.operations, support=self.support,
                    max_edit_arc_changes=self.max_edit_arc_changes)

    def check_invariants(self):
        """Deliberately expensive audit; never called by normal operations."""
        b = self.base
        assert set(self.parent) == set(self.kernel.nodes) == set(self.children)
        assert set(self.order.keys()) == {b.tin[v] for v in self.parent}
        assert len(self.parent) <= 8 * self.support if self.support else not self.parent
        expected_refs = {}
        for u, v in self.patches.items():
            assert v != b.successor[u]
            expected_refs[u] = expected_refs.get(u, 0) + 1
            expected_refs[v] = expected_refs.get(v, 0) + 1
        assert self.refs == expected_refs
        for v, p in self.parent.items():
            if p is None:
                assert v == b.root[v]
            else:
                assert v in self.children[p] and b.is_ancestor(p, v) and p != v
                for u in self.parent:
                    if u not in (v, p) and b.is_ancestor(p, u) and b.is_ancestor(u, v):
                        raise AssertionError("virtual parent skips a retained vertex")
            if not self._protected(v):
                assert len(self.children[v]) >= 2
            target = self.patches.get(v)
            if target is not None:
                expected = (target, 1)
            elif p is None:
                expected = (b.cycle_head[v], 1)
            else:
                expected = (p, b.depth[v] - b.depth[p])
            assert self.kernel.out[v] == expected
        for v in self.parent:
            for u in self.parent:
                a = b.lca(u, v)
                assert a is None or a in self.parent
        return True
