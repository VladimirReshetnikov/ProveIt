"""SeparatorPatch's general-tree *reduction validator*.

This is an executable reference for ports, exact boundary elimination,
directional clean-component summaries, LCA closure, terminal pinning, and
fully persistent sparse edge overrides. It deliberately contracts the O(k+1)
virtual skeleton explicitly on each query; it is NOT the logarithmic-time
top-tree implementation of the general theorem.

For transparent constant-time baseline corridor lookup, preprocessing stores
every ancestor/descendant corridor. This takes O(N^2 b^2) retained words and
O(N^2 b^3) boundary-algebra work in the worst case, instead of the theorem's
O(N log N) static-oracle representation. Here N is the bag count, b the
maximum bag size. The companion path_index.py implements a faster special
case with a different static representation.
"""

from dataclasses import dataclass
from typing import Iterable

from algebra import INF, Matrix, Stats, Summary, Weight, glue, make_summary, validate_weight
from persistent_avl import PersistentMap

Port = tuple[int, int]


@dataclass(frozen=True, slots=True)
class Edge:
    tail: int
    head: int
    weight: Weight
    owner: int | None = None


@dataclass
class QueryStats(Stats):
    dirty_edges: int = 0
    virtual_nodes: int = 0
    corridor_lookups: int = 0
    side_components: int = 0


@dataclass(frozen=True)
class QueryResult:
    distance: Weight
    stats: QueryStats
    virtual_nodes: tuple[int, ...]
    virtual_edges: tuple[tuple[int, int], ...]
    boundary_summary: Summary


@dataclass(frozen=True, slots=True)
class Version:
    index: "TreeIndex"
    overrides: PersistentMap = PersistentMap()

    @property
    def k(self) -> int:
        return len(self.overrides)

    def weight(self, edge_id: int) -> Weight:
        self.index._check_edge_id(edge_id)
        return self.overrides.get(edge_id, self.index.edges[edge_id].weight)

    def set_edge(self, edge_id: int, weight: Weight) -> "Version":
        self.index._check_edge_id(edge_id)
        weight = validate_weight(weight)
        if weight == self.index.edges[edge_id].weight:
            overrides = self.overrides.delete(edge_id)
        else:
            overrides = self.overrides.set(edge_id, weight)
        return self if overrides is self.overrides else Version(self.index, overrides)

    def restore(self, edge_id: int) -> "Version":
        self.index._check_edge_id(edge_id)
        overrides = self.overrides.delete(edge_id)
        return self if overrides is self.overrides else Version(self.index, overrides)

    def fork(self) -> "Version":
        return self

    def query(self, source: int, target: int) -> QueryResult:
        return self.index.query(self, source, target)

    def distance(self, source: int, target: int) -> Weight:
        return self.query(source, target).distance


class TreeIndex:
    def __init__(
        self,
        bags: Iterable[Iterable[int]],
        tree_edges: Iterable[tuple[int, int]],
        edges: Iterable[Edge | tuple[int, int, Weight]],
        root: int = 0,
    ) -> None:
        self.bags = tuple(tuple(bag) for bag in bags)
        self.nbags = len(self.bags)
        if not self.nbags or not 0 <= root < self.nbags:
            raise ValueError("A nonempty bag tree and valid root are required")
        if any(len(bag) != len(set(bag)) for bag in self.bags):
            raise ValueError("A bag cannot contain a vertex twice")
        if any(not bag for bag in self.bags):
            raise ValueError("This validator requires nonempty bags")
        self.root = root
        self.b = max(map(len, self.bags))
        tree_edges = tuple(tree_edges)
        if len(tree_edges) != self.nbags - 1:
            raise ValueError("The decomposition edges must form a tree")
        self.adj: list[list[int]] = [[] for _ in self.bags]
        seen_tree_edges = set()
        for u, v in tree_edges:
            if not (0 <= u < self.nbags and 0 <= v < self.nbags) or u == v:
                raise ValueError("Invalid decomposition edge")
            key = tuple(sorted((u, v)))
            if key in seen_tree_edges:
                raise ValueError("Duplicate decomposition edge")
            seen_tree_edges.add(key)
            self.adj[u].append(v)
            self.adj[v].append(u)
        if any(len(neighbors) > 3 for neighbors in self.adj):
            raise ValueError("The supplied decomposition must have degree at most three")
        self.tree_edges = tree_edges
        self.parent = [-1] * self.nbags
        self.depth = [0] * self.nbags
        self.tin = [0] * self.nbags
        self.tout = [0] * self.nbags
        order = []
        timer = 0
        stack = [(root, root, False)]
        while stack:
            u, p, exiting = stack.pop()
            if exiting:
                self.tout[u] = timer
                continue
            if self.parent[u] != -1:
                raise ValueError("The decomposition edges contain a cycle")
            self.parent[u] = p
            self.depth[u] = 0 if u == root else self.depth[p] + 1
            self.tin[u] = timer
            timer += 1
            order.append(u)
            stack.append((u, p, True))
            for v in reversed(self.adj[u]):
                if v != p:
                    stack.append((v, u, False))
        if len(order) != self.nbags:
            raise ValueError("The decomposition tree is disconnected")
        self.order = tuple(order)
        self.up = [tuple(self.parent)]
        for _ in range(1, max(1, self.nbags.bit_length())):
            previous = self.up[-1]
            self.up.append(tuple(previous[previous[u]] for u in range(self.nbags)))
        self.occurrences: dict[int, tuple[int, ...]] = {}
        occurrences: dict[int, list[int]] = {}
        for u, bag in enumerate(self.bags):
            for vertex in bag:
                occurrences.setdefault(vertex, []).append(u)
        for vertex, nodes in occurrences.items():
            allowed = set(nodes)
            pending = [nodes[0]]
            visited = {nodes[0]}
            while pending:
                u = pending.pop()
                for v in self.adj[u]:
                    if v in allowed and v not in visited:
                        visited.add(v)
                        pending.append(v)
            if len(visited) != len(nodes):
                raise ValueError(f"Running intersection fails for vertex {vertex}")
            self.occurrences[vertex] = tuple(nodes)
        self.vertices = tuple(occurrences)
        self.anchor = {v: nodes[0] for v, nodes in self.occurrences.items()}
        self.ports = tuple(tuple((u, v) for v in bag) for u, bag in enumerate(self.bags))
        self.positions = tuple({v: i for i, v in enumerate(bag)} for bag in self.bags)
        resolved_edges = []
        self.owned: list[list[int]] = [[] for _ in self.bags]
        for edge in edges:
            edge = edge if isinstance(edge, Edge) else Edge(*edge)
            weight = validate_weight(edge.weight)
            if edge.tail not in occurrences or edge.head not in occurrences:
                raise ValueError("Every graph endpoint must occur in a bag")
            owner = edge.owner
            if owner is None:
                owner = next((u for u in occurrences[edge.tail]
                              if edge.head in self.positions[u]), None)
            if owner is None or not 0 <= owner < self.nbags:
                raise ValueError("Every supported arc must be covered by a bag")
            if edge.tail not in self.positions[owner] or edge.head not in self.positions[owner]:
                raise ValueError("An arc's owner bag must contain both endpoints")
            self.owned[owner].append(len(resolved_edges))
            resolved_edges.append(Edge(edge.tail, edge.head, weight, owner))
        self.edges = tuple(resolved_edges)
        self.preprocessing_stats = Stats()
        self.local_baseline = tuple(self._local(u, {}, self.preprocessing_stats)
                                    for u in range(self.nbags))
        self.directional: dict[tuple[int, int], Summary] = {}
        for u in reversed(self.order):
            if u != root:
                p = self.parent[u]
                self.directional[u, p] = self._with_sides(u, {p}, {}, self.preprocessing_stats)
        for u in self.order:
            for v in self.adj[u]:
                if self.parent[v] == u and v != root:
                    self.directional[u, v] = self._with_sides(u, {v}, {}, self.preprocessing_stats)
        self.connectors = {}
        for u, v in self.tree_edges:
            common = set(self.bags[u]).intersection(self.bags[v])
            arcs = [((u, x), (v, x), 0) for x in common]
            arcs += [((v, x), (u, x), 0) for x in common]
            connector = make_summary(self.ports[u] + self.ports[v], arcs, self.preprocessing_stats)
            self.connectors[u, v] = connector
            self.connectors[v, u] = connector
        self.corridors: dict[tuple[int, int], Summary] = {}
        for start in self.order:
            pending = [(v, self.connectors[start, v]) for v in self.adj[start]
                       if v != self.parent[start]]
            while pending:
                end, corridor = pending.pop()
                self.corridors[start, end] = corridor
                for child in self.adj[end]:
                    if child == self.parent[end]:
                        continue
                    middle = self._with_sides(end, {self.parent[end], child}, {},
                                              self.preprocessing_stats)
                    next_corridor = glue((corridor, middle, self.connectors[end, child]),
                                         self.ports[start] + self.ports[child],
                                         self.preprocessing_stats)
                    pending.append((child, next_corridor))
        self.baseline = Version(self)

    def _check_edge_id(self, edge_id: int) -> None:
        if isinstance(edge_id, bool) or not isinstance(edge_id, int) or not 0 <= edge_id < len(self.edges):
            raise IndexError("Unknown fixed-support edge handle")

    def _local(self, bag: int, overrides: dict[int, Weight], stats: Stats) -> Summary:
        return make_summary(self.ports[bag],
                            (((bag, self.edges[i].tail), (bag, self.edges[i].head),
                              overrides.get(i, self.edges[i].weight)) for i in self.owned[bag]),
                            stats)

    def _with_sides(self, bag: int, blocked: set[int], overrides: dict[int, Weight],
                    stats: Stats) -> Summary:
        local = self._local(bag, overrides, stats) if overrides else self.local_baseline[bag]
        summaries = [local]
        for neighbor in self.adj[bag]:
            if neighbor in blocked:
                continue
            side = self.directional[neighbor, bag]
            common = [x for x in self.bags[bag] if x in self.positions[neighbor]]
            matrix = tuple(tuple(side.matrix[self.positions[neighbor][a]][self.positions[neighbor][b]]
                                 for b in common) for a in common)
            summaries.append(Summary(tuple((bag, x) for x in common), matrix))
            if isinstance(stats, QueryStats):
                stats.side_components += 1
        return glue(summaries, self.ports[bag], stats)

    def is_ancestor(self, u: int, v: int) -> bool:
        return self.tin[u] <= self.tin[v] < self.tout[u]

    def lift(self, u: int, steps: int) -> int:
        if steps < 0 or steps > self.depth[u]:
            raise ValueError("Invalid ancestor distance")
        bit = 0
        while steps:
            if steps & 1:
                u = self.up[bit][u]
            steps >>= 1
            bit += 1
        return u

    def lca(self, u: int, v: int) -> int:
        if self.is_ancestor(u, v):
            return u
        if self.is_ancestor(v, u):
            return v
        for ancestors in reversed(self.up):
            if not self.is_ancestor(ancestors[u], v):
                u = ancestors[u]
        return self.parent[u]

    def child_on_path(self, ancestor: int, descendant: int) -> int:
        if ancestor == descendant or not self.is_ancestor(ancestor, descendant):
            raise ValueError("A strict ancestor/descendant pair is required")
        return self.lift(descendant, self.depth[descendant] - self.depth[ancestor] - 1)

    def virtual_tree(self, pins: Iterable[int]) -> tuple[tuple[int, ...], tuple[tuple[int, int], ...]]:
        pins = set(pins) | {self.root}
        initial = sorted(pins, key=self.tin.__getitem__)
        nodes = set(initial)
        nodes.update(self.lca(a, b) for a, b in zip(initial, initial[1:]))
        ordered = tuple(sorted(nodes, key=self.tin.__getitem__))
        stack: list[int] = []
        edges = []
        for node in ordered:
            while stack and not self.is_ancestor(stack[-1], node):
                stack.pop()
            if stack:
                edges.append((stack[-1], node))
            stack.append(node)
        assert len(ordered) <= 2 * len(pins) - 1
        return ordered, tuple(edges)

    def query(self, version: Version, source: int, target: int) -> QueryResult:
        if version.index is not self:
            raise ValueError("Version belongs to a different index")
        if source not in self.anchor or target not in self.anchor:
            raise KeyError("Query terminal is absent from the graph")
        overrides = dict(version.overrides.items())
        pins = {self.root, self.anchor[source], self.anchor[target]}
        pins.update(self.edges[i].owner for i in overrides)
        nodes, virtual_edges = self.virtual_tree(pins)
        used: dict[int, set[int]] = {u: set() for u in nodes}
        children: dict[int, list[int]] = {u: [] for u in nodes}
        for u, v in virtual_edges:
            used[u].add(self.child_on_path(u, v))
            used[v].add(self.parent[v])
            children[u].append(v)
        stats = QueryStats(dirty_edges=version.k, virtual_nodes=len(nodes))
        terminals = {(self.anchor[source], source), (self.anchor[target], target)}
        aggregates = {}
        for u in reversed(nodes):
            pieces = [self._with_sides(u, used[u], overrides, stats)]
            for v in children[u]:
                corridor = self.corridors[u, v]
                stats.corridor_lookups += 1
                child = aggregates[v]
                keep = self.ports[u] + tuple(x for x in child.boundary if x in terminals)
                pieces.append(glue((corridor, child), keep, stats))
            keep = self.ports[u] + tuple(x for piece in pieces for x in piece.boundary if x in terminals)
            aggregates[u] = glue(pieces, keep, stats)
        result = aggregates[self.root]
        value = result.distance((self.anchor[source], source), (self.anchor[target], target))
        return QueryResult(value, stats, nodes, virtual_edges, result)

    def expanded_graph(self, version: Version | None = None) -> tuple[tuple[Port, ...], tuple]:
        """Return the port-expanded graph, for independent small-instance checks."""
        version = version or self.baseline
        if version.index is not self:
            raise ValueError("Version belongs to a different index")
        arcs = []
        for i, edge in enumerate(self.edges):
            arcs.append(((edge.owner, edge.tail), (edge.owner, edge.head), version.weight(i)))
        for u, v in self.tree_edges:
            for x in set(self.bags[u]).intersection(self.bags[v]):
                arcs.extend((((u, x), (v, x), 0), ((v, x), (u, x), 0)))
        return tuple(port for ports in self.ports for port in ports), tuple(arcs)

    def direct_distances(self, version: Version | None = None) -> Summary:
        """Uncompressed original-graph Floyd--Warshall oracle (validation only)."""
        version = version or self.baseline
        if version.index is not self:
            raise ValueError("Version belongs to a different index")
        return make_summary(self.vertices, ((edge.tail, edge.head, version.weight(i))
                                           for i, edge in enumerate(self.edges)))
