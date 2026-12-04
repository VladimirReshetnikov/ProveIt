"""Exact, independent link and balance scenarios on a preprocessed tree."""
from dataclasses import dataclass
from heapq import heappop, heappush
from numbers import Rational
from typing import Callable


@dataclass(frozen=True)
class OverlayResult:
    cost: Rational
    shortcut_flows: tuple
    # (ancestor, descendant, increment to every child-to-parent flow).
    path_increments: tuple


def _virtual_tree(index, terminals):
    """Return vertices in preorder and the compressed parent of each nonroot."""
    ordered = sorted(set(terminals) | {index.root}, key=index.tin.__getitem__)
    junctions = {index.lca(a, b) for a, b in zip(ordered, ordered[1:])}
    vertices = sorted(set(ordered) | junctions, key=index.tin.__getitem__)
    parents = {}
    stack = []
    for vertex in vertices:
        while stack and not index.ancestor(stack[-1], vertex):
            stack.pop()
        if stack:
            parents[vertex] = stack[-1]
        stack.append(vertex)
    return vertices, parents


def _check_links(index, links):
    links = list(links)
    for u, v, price in links:
        if not (0 <= u < index.n and 0 <= v < index.n):
            raise ValueError("shortcut endpoint outside the tree")
        if not isinstance(price, int) or price < 0:
            raise ValueError("expected a nonnegative integer tariff")
    return links


def jointly_improves(index, links):
    """Test whether a set of symmetric, uncapacitated links gives strict savings."""
    links = _check_links(index, links)
    vertices, parents = _virtual_tree(index, (v for u, w, _ in links for v in (u, w)))
    pos = {v: i for i, v in enumerate(vertices)}
    constraints = []
    for child, parent in parents.items():
        signed, zero = index.path_slope(parent, child)
        constraints.append((pos[parent], pos[child], signed + zero))
        constraints.append((pos[child], pos[parent], -signed + zero))
    for u, v, price in links:
        constraints.extend([(pos[u], pos[v], price), (pos[v], pos[u], price)])
    # Initial zero distances implement a super-source to every vertex.
    distance = [0] * len(vertices)
    for _ in vertices:
        changed = False
        for u, v, limit in constraints:
            if distance[u] + limit < distance[v]:
                distance[v] = distance[u] + limit
                changed = True
        if not changed:
            return False
    return True


@dataclass
class _Arc:
    tail: int
    head: int
    cost: Callable[[int], int]
    flow: int


def _minimize(arcs, n_vertices, bound):
    """Integral convex capacity scaling from a feasible flow.

    Potential units are held fixed across scales. A step cost is multiplied
    by initial_scale / step, an integer, to compare per-unit marginal costs.
    """
    if bound == 0 or not arcs:
        return
    initial_scale = 1 << (2 * bound).bit_length()
    step = initial_scale
    potential = [0] * n_vertices
    while step > 1:
        step //= 2
        multiplier = initial_scale // step
        excess = [0] * n_vertices

        def directions(arc):
            old_cost = arc.cost(arc.flow)
            for sign, u, v in ((1, arc.tail, arc.head), (-1, arc.head, arc.tail)):
                after = arc.flow + sign * step
                if -bound <= after <= bound:
                    reduced = (arc.cost(after) - old_cost) * multiplier + potential[u] - potential[v]
                    yield sign, u, v, reduced

        for arc in arcs:
            for sign, u, v, reduced in directions(arc):
                if reduced < 0:
                    arc.flow += sign * step
                    excess[u] -= step
                    excess[v] += step
                    break

        while True:
            source = next((u for u, e in enumerate(excess) if e > 0), None)
            if source is None:
                break
            graph = [[] for _ in range(n_vertices)]
            for i, arc in enumerate(arcs):
                for sign, u, v, reduced in directions(arc):
                    if reduced < 0:
                        raise AssertionError("negative reduced cost after cleaning")
                    graph[u].append((v, reduced, i, sign))
            dist = [None] * n_vertices
            pred = [None] * n_vertices
            dist[source] = 0
            queue = [(0, source)]
            while queue:
                d, u = heappop(queue)
                if d != dist[u]:
                    continue
                if excess[u] < 0:
                    target = u
                    break
                for v, length, i, sign in graph[u]:
                    candidate = d + length
                    if dist[v] is None or candidate < dist[v]:
                        dist[v] = candidate
                        pred[v] = (u, i, sign)
                        heappush(queue, (candidate, v))
            else:
                raise AssertionError("feasible reference implies a reachable deficit")
            cutoff = dist[target]
            for v, d in enumerate(dist):
                potential[v] += cutoff if d is None else min(d, cutoff)
            v = target
            while v != source:
                u, i, sign = pred[v]
                arcs[i].flow += sign * step
                v = u
            excess[source] -= step
            excess[target] += step


def solve_overlay(index, links=(), edits=()):
    """Return an exact optimum, signed link flows, and a compact tree witness.

    links: (u, v, price) triples. edits: (vertex, signed increase in supply)
    pairs with zero total. All inputs in this reference are integers.
    """
    links = _check_links(index, links)
    edits_by_site = {}
    for vertex, delta in edits:
        if not isinstance(delta, int) or not 0 <= vertex < index.n:
            raise ValueError("expected an integer edit at a tree vertex")
        edits_by_site[vertex] = edits_by_site.get(vertex, 0) + delta
    if sum(edits_by_site.values()) != 0:
        raise ValueError("balance edits must sum to zero")
    edits_by_site = {v: b for v, b in edits_by_site.items() if b}
    vertices, parents = _virtual_tree(index, set(edits_by_site) | {v for a,b,_ in links for v in (a,b)})
    pos = {v: i for i, v in enumerate(vertices)}
    net = dict(edits_by_site)
    core_paths = []
    outside = index.base_cost
    arcs = []
    for child in reversed(vertices[1:]):
        parent = parents[child]
        shift = net.get(child, 0)
        net[parent] = net.get(parent, 0) + shift

        def price(z, p=parent, v=child):
            return index.path_cost(p, v, z)

        core_paths.append((parent, child))
        outside -= price(0)
        arcs.append(_Arc(pos[child], pos[parent], price, shift))
    n_paths = len(arcs)
    for u, v, tariff in links:
        arcs.append(_Arc(pos[u], pos[v], lambda x, c=tariff: c * abs(x), 0))
    bound = 2 * index.total_supply + sum(b for b in edits_by_site.values() if b > 0)
    if any(u != v for u, v, _ in links):
        _minimize(arcs, len(vertices), bound)
    return OverlayResult(
        outside + sum(a.cost(a.flow) for a in arcs),
        tuple(a.flow for a in arcs[n_paths:]),
        tuple((p, v, a.flow) for (p, v), a in zip(core_paths, arcs)),
    )
