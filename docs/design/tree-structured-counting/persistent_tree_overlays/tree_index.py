"""Division-free persistent tree contraction and marked-terminal extraction.

Tables are flat tuples in row-major order, with coordinates in the supplied
scope order. Vertices are 0..n-1. A version is the immutable root returned by
the constructor or an edit. Versions belong to a single index.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product
from math import prod


@dataclass(frozen=True, slots=True)
class Arithmetic:
    modulus: int | None = None
    cap: int | None = None

    def __post_init__(self):
        if self.modulus is not None and (self.modulus < 2 or self.cap is not None):
            raise ValueError("choose a modulus >= 2 or a positive cap")
        if self.cap is not None and self.cap < 1:
            raise ValueError("cap must be positive")

    def reduce(self, x):
        if self.modulus is not None:
            return x % self.modulus
        if self.cap is not None:
            if x < 0:
                raise ValueError("capped counting requires nonnegative inputs")
            return min(self.cap, x)
        return x


@dataclass(frozen=True, slots=True)
class Value:
    table: tuple
    children: tuple = ()


@dataclass(frozen=True, slots=True)
class Gate:
    scope: tuple
    children: tuple
    plan: tuple


@dataclass(frozen=True, slots=True)
class Kernel:
    # 'scalar' handles the empty-terminal case; otherwise it is one.
    scalar: int
    unaries: dict
    edges: tuple
    opened: int
    frontier: int


def contraction_plan(q, scopes, result):
    variables = tuple(dict.fromkeys(v for scope in scopes for v in scope))
    axes = {v: i for i, v in enumerate(variables)}

    def offset(spins, scope):
        index = 0
        for v in scope:
            index = q * index + spins[axes[v]]
        return index

    plan = [[] for _ in range(q ** len(result))]
    for spins in product(range(q), repeat=len(variables)):
        plan[offset(spins, result)].append(tuple(offset(spins, s) for s in scopes))
    return tuple(tuple(terms) for terms in plan)


def evaluate(plan, inputs, arithmetic):
    return tuple(arithmetic.reduce(sum(prod(t[i] for t, i in zip(inputs, indices))
                                       for indices in terms)) for terms in plan)


class TreeIndex:
    def __init__(self, q, unaries, edges, arithmetic=Arithmetic(modulus=101)):
        """Build from n unary vectors and n-1 triples (u, v, edge_table)."""
        self.q, self.arithmetic = q, arithmetic
        n = len(unaries)
        if q < 2 or n < 1 or len(edges) != n - 1:
            raise ValueError("a nonempty tree and q >= 2 are required")
        self.gates, self.parent, self.slot = [], [], []
        values = []

        def node(scope, children=(), raw=None):
            gate_id = len(self.gates)
            if raw is not None:
                if len(raw) != q ** len(scope):
                    raise ValueError("table length does not match scope")
                table = tuple(map(arithmetic.reduce, raw))
                plan, subtree = (), ()
            else:
                plan = contraction_plan(q, [self.gates[c].scope for c in children], scope)
                subtree = tuple(values[c] for c in children)
                table = evaluate(plan, [v.table for v in subtree], arithmetic)
            self.gates.append(Gate(tuple(scope), tuple(children), plan))
            values.append(Value(table, subtree))
            self.parent.append(-1)
            self.slot.append(-1)
            for i, c in enumerate(children):
                self.parent[c], self.slot[c] = gate_id, i
            return gate_id

        self.n = n
        unary = [node((v,), raw=f) for v, f in enumerate(unaries)]
        self.unary_leaves = tuple(unary)
        graph = [{} for _ in range(n)]
        for u, v, table in edges:
            if not (0 <= u < n and 0 <= v < n) or u == v or v in graph[u]:
                raise ValueError("invalid tree edge")
            graph[u][v] = graph[v][u] = node((u, v), raw=table)
        if max(map(len, graph)) > 3:
            raise ValueError("tree degree exceeds 3")
        seen, stack = {0}, [0]
        while stack:
            for v in graph[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            raise ValueError("tree must be connected")

        self.edge_leaves = tuple(range(n, n + len(edges)))
        active = list(range(n))
        self.rounds = 0
        while len(active) > 1:
            chosen, blocked = [], set()
            for v in active:
                if len(graph[v]) <= 2 and v not in blocked:
                    chosen.append(v)
                    blocked.update(graph[v])
            pending = {}
            for v in chosen:
                nbrs = tuple(graph[v])
                inputs = (unary[v], *graph[v].values())
                out = node(nbrs, inputs)
                for u in nbrs:
                    del graph[u][v]
                if len(nbrs) == 1:
                    pending.setdefault(nbrs[0], []).append(out)
                else:
                    a, b = nbrs
                    graph[a][b] = graph[b][a] = out
                graph[v].clear()
            for u, messages in pending.items():
                unary[u] = node((u,), (unary[u], *messages))
            removed = set(chosen)
            active = [v for v in active if v not in removed]
            self.rounds += 1
        self.top = node((), (unary[active[0]],))
        self.base = values[self.top]

    def _replace(self, root, leaf, raw):
        if len(raw) != self.q ** len(self.gates[leaf].scope):
            raise ValueError("wrong table size")
        path = []
        g = leaf
        while self.parent[g] >= 0:
            path.append((self.parent[g], self.slot[g]))
            g = self.parent[g]
        spine = []
        current = root
        for g, i in reversed(path):
            spine.append((g, i, current))
            current = current.children[i]
        current = Value(tuple(map(self.arithmetic.reduce, raw)))
        for g, i, old in reversed(spine):
            children = list(old.children)
            children[i] = current
            table = evaluate(self.gates[g].plan, [c.table for c in children], self.arithmetic)
            current = Value(table, tuple(children))
        return current

    def set_vertex(self, version, v, table):
        if not 0 <= v < self.n:
            raise IndexError(v)
        return self._replace(version, self.unary_leaves[v], table)

    def set_edge(self, version, edge_number, table):
        if not 0 <= edge_number < len(self.edge_leaves):
            raise IndexError(edge_number)
        return self._replace(version, self.edge_leaves[edge_number], table)

    def kernel(self, version, terminals):
        terminals = set(terminals)
        if not terminals:
            return Kernel(version.table[0], {}, (), 0, 1)
        opened = set()
        for v in terminals:
            if not 0 <= v < self.n:
                raise IndexError(v)
            g = self.parent[self.unary_leaves[v]]
            while g >= 0 and g not in opened:
                opened.add(g)
                g = self.parent[g]

        unary, graph = {}, {}
        frontier = 0
        stack = [(self.top, version)]
        q, arithmetic = self.q, self.arithmetic
        ones = (1,) * q

        def touch(v):
            if v not in unary:
                unary[v] = ones
                graph[v] = {}

        def multiply_unary(v, f):
            unary[v] = tuple(arithmetic.reduce(a * b) for a, b in zip(unary[v], f))

        def put_edge(a, b, f):
            graph[a][b] = f
            graph[b][a] = tuple(f[i + q * j] for i in range(q) for j in range(q))

        while stack:
            g, value = stack.pop()
            gate = self.gates[g]
            if g in opened:
                stack.extend(zip(gate.children, value.children))
                continue
            frontier += 1
            for v in gate.scope:
                touch(v)
            if len(gate.scope) == 1:
                multiply_unary(gate.scope[0], value.table)
            else:
                put_edge(*gate.scope, value.table)

        queue = deque(v for v in graph if v not in terminals and len(graph[v]) <= 2)
        while queue:
            v = queue.popleft()
            if v not in graph or v in terminals or len(graph[v]) > 2:
                continue
            neighbors = tuple(graph[v])
            args = (unary[v], *graph[v].values())
            scopes = [(v,), *((v, u) for u in neighbors)]
            table = evaluate(contraction_plan(q, scopes, neighbors), args, arithmetic)
            for u in neighbors:
                del graph[u][v]
            del graph[v], unary[v]
            if len(neighbors) == 1:
                multiply_unary(neighbors[0], table)
            else:
                put_edge(*neighbors, table)
            for u in neighbors:
                if u not in terminals and len(graph[u]) <= 2:
                    queue.append(u)
        edges = tuple((a, b, f) for a in graph for b, f in graph[a].items() if a < b)
        return Kernel(1, unary, edges, len(opened), frontier)

    def batch(self, version, vertex_changes=(), edge_changes=()):
        """Replace several factors together. Each input item is (index, table)."""
        updates = {}
        for changes, leaves in ((vertex_changes, self.unary_leaves), (edge_changes, self.edge_leaves)):
            for i, table in changes:
                if not 0 <= i < len(leaves):
                    raise IndexError(i)
                leaf = leaves[i]
                if len(table) != self.q ** len(self.gates[leaf].scope):
                    raise ValueError("wrong table size")
                updates[leaf] = tuple(map(self.arithmetic.reduce, table))
        if not updates:
            return version
        opened = set()
        for leaf in updates:
            g = self.parent[leaf]
            while g >= 0 and g not in opened:
                opened.add(g)
                g = self.parent[g]

        def rebuild(g, value):
            if g in updates:
                return Value(updates[g])
            if g not in opened:
                return value
            gate = self.gates[g]
            children = tuple(rebuild(c, child) for c, child in zip(gate.children, value.children))
            return Value(evaluate(gate.plan, [c.table for c in children], self.arithmetic), children)

        return rebuild(self.top, version)

    def query(self, version, extra_edges=(), evidence=(), *, stats=None):
        """Contract the temporary graph. Evidence records are (u, unary_vector)."""
        from block_backend import contract
        extra_edges, evidence = tuple(extra_edges), tuple(evidence)
        marks = [u for u, _ in evidence]
        for u, v, _ in extra_edges:
            marks.extend((u, v))
        kernel = self.kernel(version, marks)
        if not kernel.unaries:
            return kernel.scalar
        number = {v: i for i, v in enumerate(kernel.unaries)}
        unary = list(kernel.unaries.values())
        for v, table in evidence:
            if len(table) != self.q:
                raise ValueError("wrong evidence size")
            i = number[v]
            unary[i] = tuple(self.arithmetic.reduce(a * self.arithmetic.reduce(b))
                             for a, b in zip(unary[i], table))
        edges = []
        for u, v, table in (*kernel.edges, *extra_edges):
            if len(table) != self.q ** 2:
                raise ValueError("wrong pair table size")
            rows = tuple(tuple(self.arithmetic.reduce(x) for x in table[j:j+self.q])
                         for j in range(0, len(table), self.q))
            edges.append((number[u], number[v], rows))
        return contract(unary, edges, modulus=self.arithmetic.modulus, cap=self.arithmetic.cap,
                        stats=stats)
