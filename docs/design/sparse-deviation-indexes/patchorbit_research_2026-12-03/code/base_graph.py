"""Static O(1)-query primitives for a preprocessed functional graph.

The input is a function ``successor: {0,...,n-1} -> {0,...,n-1}``.
For each weak component we cut the outgoing edge of its smallest cycle
vertex, obtaining a rooted tree.  ``parent[root] == root`` is a sentinel,
not a change to the original function used by ``jump``.

Construction takes O(n log(n+2)) time and words.  LCA uses Euler-tour RMQ
with a sparse table.  Level ancestors use one power-of-two jump followed
by one lookup in an extended longest-path ladder, as in Theorem 8 of:

    M. A. Bender and M. Farach-Colton, The Level Ancestor Problem
    simplified, Theoretical Computer Science 321 (2004), 5--12.
    https://doi.org/10.1016/j.tcs.2003.05.002
    https://www3.cs.stonybrook.edu/~bender/newpub/2004-level.pdf

Queries use O(1) RAM operations, including highest-set-bit and integer
division.  Python permits arbitrarily large ``jump`` counts; the bit cost
of their arithmetic is not constant.  All construction traversals are
iterative.  This module has no mutable per-scenario state.
"""

from __future__ import annotations

from operator import index
from types import MappingProxyType
from typing import Iterable


class BaseGraph:
    """Immutable shared baseline, with vertices numbered 0 through n-1.

    Public arrays are tuples.  ``root[v]`` (also ``component[v]``) is the
    selected root of v's original weak component.  ``tin`` and ``tout``
    describe half-open intervals in one preorder of the cut forest.
    ``lca`` returns ``None`` for vertices in different components.
    ``tree_ancestor(v, d)`` climbs d *edges*, rather than requesting depth d.
    """

    def __init__(self, successor: Iterable[int]) -> None:
        succ = tuple(index(v) for v in successor)
        n = len(succ)
        if any(v < 0 or v >= n for v in succ):
            raise ValueError("each successor must be a vertex in range(n)")
        self.n = n
        self.successor = succ
        self.f0 = succ

        # Every unfinished walk belongs to the current traversal, since
        # all vertices of a previous traversal are changed to state 2.
        state = [0] * n
        roots = []
        for start in range(n):
            if state[start]:
                continue
            walk = []
            v = start
            while state[v] == 0:
                state[v] = 1
                walk.append(v)
                v = succ[v]
            if state[v] == 1:
                chosen = v
                u = succ[v]
                while u != v:
                    chosen = min(chosen, u)
                    u = succ[u]
                roots.append(chosen)
            for u in walk:
                state[u] = 2
        roots.sort()
        self.roots = tuple(roots)

        parent = list(succ)
        for r in roots:
            parent[r] = r
        children: list[list[int]] = [[] for _ in range(n)]
        for v, p in enumerate(parent):
            if v != p:
                children[p].append(v)
        self.parent = tuple(parent)
        self.children = tuple(tuple(row) for row in children)

        component = [-1] * n
        depth = [0] * n
        tin = [0] * n
        tout = [0] * n
        first = [-1] * n
        euler = []
        postorder = []
        timer = 0
        for r in roots:
            component[r] = r
            tin[r] = timer
            timer += 1
            first[r] = len(euler)
            euler.append(r)
            stack = [(r, 0)]
            while stack:
                v, next_child = stack[-1]
                if next_child < len(children[v]):
                    u = children[v][next_child]
                    stack[-1] = (v, next_child + 1)
                    component[u] = r
                    depth[u] = depth[v] + 1
                    tin[u] = timer
                    timer += 1
                    first[u] = len(euler)
                    euler.append(u)
                    stack.append((u, 0))
                else:
                    tout[v] = timer
                    postorder.append(v)
                    stack.pop()
                    if stack:
                        euler.append(stack[-1][0])
        self.root = tuple(component)
        self.component = self.root
        self.depth = tuple(depth)
        self.tin = tuple(tin)
        self.tout = tuple(tout)
        self.first = tuple(first)
        self.cycle_head = MappingProxyType({r: succ[r] for r in roots})
        self.cycle_length = MappingProxyType(
            {r: depth[succ[r]] + 1 for r in roots}
        )

        # Sparse-table RMQ stores the minimizing vertex itself.
        rmq = [tuple(euler)] if euler else []
        half = 1
        while 2 * half <= len(euler):
            previous = rmq[-1]
            row = tuple(
                previous[i]
                if depth[previous[i]] <= depth[previous[i + half]]
                else previous[i + half]
                for i in range(len(euler) - 2 * half + 1)
            )
            rmq.append(row)
            half *= 2
        self._rmq = tuple(rmq)

        max_depth = max(depth, default=0)
        up = [tuple(parent)] if max_depth else []
        for _ in range(1, max_depth.bit_length()):
            previous = up[-1]
            up.append(tuple(previous[previous[v]] for v in range(n)))
        self._up = tuple(up)

        # Height is measured in vertices.  Picking a maximum-height child
        # gives a partition into longest downward paths.
        height = [1] * n
        long_child = [-1] * n
        for v in postorder:
            for u in children[v]:
                if height[u] + 1 > height[v]:
                    height[v] = height[u] + 1
                    long_child[v] = u
        ladders = []
        ladder_id = [-1] * n
        ladder_position = [-1] * n
        for top in range(n):
            if parent[top] != top and long_child[parent[top]] == top:
                continue
            original = []
            u = top
            while u != -1:
                original.append(u)
                u = long_child[u]
            extension = []
            if parent[top] != top:
                u = parent[top]
                for _ in range(len(original)):
                    extension.append(u)
                    if parent[u] == u:
                        break
                    u = parent[u]
            ladder = tuple(reversed(extension)) + tuple(original)
            lid = len(ladders)
            ladders.append(ladder)
            for i, v in enumerate(original):
                ladder_id[v] = lid
                ladder_position[v] = len(extension) + i
        self._ladders = tuple(ladders)
        self._ladder_id = tuple(ladder_id)
        self._ladder_position = tuple(ladder_position)

    @property
    def ladder_cells(self) -> int:
        """Diagnostic count; not an online graph operation."""
        return sum(map(len, self._ladders))

    @property
    def preprocessing_cells(self) -> dict[str, int]:
        """Diagnostic table sizes, excluding Python object overhead."""
        return {
            "vertices": self.n,
            "ladders": self.ladder_cells,
            "ancestor_jumps": sum(map(len, self._up)),
            "lca_rmq": sum(map(len, self._rmq)),
        }

    def _vertex(self, v: int) -> int:
        v = index(v)
        if v < 0 or v >= self.n:
            raise IndexError("vertex outside range(n)")
        return v

    def is_ancestor(self, a: int, b: int) -> bool:
        """Whether a is an ancestor of b in the *cut* baseline forest."""
        a, b = self._vertex(a), self._vertex(b)
        return self.tin[a] <= self.tin[b] < self.tout[a]

    def lca(self, a: int, b: int) -> int | None:
        """Lowest common ancestor in the cut forest, or None across trees."""
        a, b = self._vertex(a), self._vertex(b)
        if self.root[a] != self.root[b]:
            return None
        left, right = self.first[a], self.first[b]
        if left > right:
            left, right = right, left
        h = (right - left + 1).bit_length() - 1
        row = self._rmq[h]
        x, y = row[left], row[right - (1 << h) + 1]
        return x if self.depth[x] <= self.depth[y] else y

    def tree_ancestor(self, v: int, d: int) -> int:
        """Return the vertex d parent edges above v, in O(1) RAM time.

        A single jump of 2**h edges reaches u.  Since v is a descendant of
        u at distance 2**h, height(u) exceeds the remaining climb.  The
        extended longest-path ladder belonging to u therefore contains
        the answer.  This is not a loop over the set bits of d.
        """
        v, d = self._vertex(v), index(d)
        if d < 0 or d > self.depth[v]:
            raise ValueError("ancestor distance must lie in [0, depth[v]]")
        if d == 0:
            return v
        h = d.bit_length() - 1
        u = self._up[h][v]
        remainder = d - (1 << h)
        ladder = self._ladders[self._ladder_id[u]]
        position = self._ladder_position[u] - remainder
        # Valid distances imply position >= 0 by the ladder argument.
        return ladder[position]

    def jump(self, v: int, t: int) -> int:
        """Return successor iterated t times; zero steps returns v."""
        v, t = self._vertex(v), index(t)
        if t < 0:
            raise ValueError("jump count must be nonnegative")
        if t <= self.depth[v]:
            return self.tree_ancestor(v, t)
        r = self.root[v]
        remainder = (t - self.depth[v]) % self.cycle_length[r]
        if remainder == 0:
            return r
        return self.tree_ancestor(self.cycle_head[r], remainder - 1)
