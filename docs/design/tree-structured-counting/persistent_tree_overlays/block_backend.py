"""Blockwise contraction of finite-alphabet pair-factor graphs.

contract(unary, edges, modulus=p) returns a residue.
contract(unary, edges, cap=C) returns min(C, the nonnegative count).
With neither option, arithmetic uses exact Python integers. All unary factors have the same positive length d. Tables are d-by-d
row-major in the listed endpoint order. The backend enumerates the small
residual core; it does not implement the subexponential contraction theorem.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product


@dataclass
class BlockStats:
    blocks: int = 0
    cyclic_blocks: int = 0
    max_block_rank: int = 0
    max_core_vertices: int = 0
    enumerated_assignments: int = 0


class _Arithmetic:
    def __init__(self, modulus, cap):
        if modulus is not None and cap is not None:
            raise ValueError("select a modulus or a saturation cap")
        if modulus is not None and (not isinstance(modulus, int) or modulus < 2):
            raise ValueError("modulus must be an integer at least two")
        if cap is not None and (not isinstance(cap, int) or cap < 1):
            raise ValueError("cap must be a positive integer")
        self.modulus = modulus
        self.cap = cap

    def reduce(self, x):
        if self.modulus is not None:
            return x % self.modulus
        if self.cap is not None:
            if x < 0:
                raise ValueError("capped arithmetic needs nonnegative weights")
            return min(x, self.cap)
        return x

    def vector_product(self, a, b):
        return tuple(self.reduce(x * y) for x, y in zip(a, b))


def _transpose(table):
    return tuple(zip(*table))


def _add_pair(adj, u, v, table, arithmetic):
    """Store both orientations, folding parallel factors entrywise."""
    previous = adj[u].get(v)
    if previous is not None:
        table = tuple(arithmetic.vector_product(row1, row2)
                      for row1, row2 in zip(previous, table))
    adj[u][v] = table
    adj[v][u] = _transpose(table)


def _blocks(adj):
    """Iterative Tarjan edge-stack algorithm on a loopless simple graph."""
    n = len(adj)
    seen = [-1] * n
    low = [0] * n
    parent = [-1] * n
    time = 0
    blocks = []
    for root in range(n):
        if seen[root] >= 0:
            continue
        seen[root] = low[root] = time
        time += 1
        edge_stack = []
        dfs = [(root, iter(adj[root]))]
        while dfs:
            u, neighbors = dfs[-1]
            v = next(neighbors, None)
            if v is None:
                dfs.pop()
                p = parent[u]
                if p >= 0:
                    low[p] = min(low[p], low[u])
                    if low[u] >= seen[p]:
                        block = []
                        while True:
                            edge = edge_stack.pop()
                            block.append(edge)
                            if edge == (p, u):
                                break
                        blocks.append(block)
                continue
            if seen[v] < 0:
                edge_stack.append((u, v))
                parent[v] = u
                seen[v] = low[v] = time
                time += 1
                dfs.append((v, iter(adj[v])))
            elif v != parent[u] and seen[v] < seen[u]:
                edge_stack.append((u, v))
                low[u] = min(low[u], seen[v])
    return blocks


def _into_neighbor(weights, table, arithmetic):
    """Sum the state at a leaf. Rows of table refer to its neighbor."""
    return tuple(arithmetic.reduce(sum(x * y for x, y in zip(row, weights)))
                 for row in table)


def _cyclic_message(block, root, weights, original, vertices, arithmetic, stats):
    adj = {u: {} for u in vertices}
    unary = {u: weights[u] for u in vertices}
    alphabet = range(len(weights[root]))
    unary[root] = (1,) * len(alphabet)   # The parent owns its unary outside this block.
    for u, v in block:
        adj[u][v] = original[u][v]
        adj[v][u] = original[v][u]

    queue = deque(u for u in vertices if u != root and len(adj[u]) <= 2)
    while queue:
        u = queue.popleft()
        if u not in adj:
            continue
        neighbors = tuple(adj[u])
        weights_u = unary.pop(u)
        if len(neighbors) == 1:
            v, = neighbors
            message = _into_neighbor(weights_u, adj[v][u], arithmetic)
            unary[v] = arithmetic.vector_product(unary[v], message)
        else:
            v, w = neighbors
            left, right = adj[v][u], adj[u][w]
            table = tuple(tuple(arithmetic.reduce(
                sum(left[i][a] * weights_u[a] * right[a][j] for a in alphabet))
                for j in alphabet) for i in alphabet)
            _add_pair(adj, v, w, table, arithmetic)
        del adj[u]
        for v in neighbors:
            del adj[v][u]
            if v != root and len(adj[v]) <= 2:
                queue.append(v)

    # Enumeration implements an exact, small-instance replacement for the
    # theoretical backend. All entries of the outgoing message are collected.
    core = list(adj)
    core_index = {u: i for i, u in enumerate(core)}
    edges = [(core_index[u], core_index[v], table)
             for u in core for v, table in adj[u].items() if u < v]
    local = [unary[u] for u in core]
    stats.max_core_vertices = max(stats.max_core_vertices, len(core))
    stats.enumerated_assignments += len(alphabet) ** len(core)
    answer = [0] * len(alphabet)
    for assignment in product(alphabet, repeat=len(core)):
        value = 1
        for w, bit in zip(local, assignment):
            value = arithmetic.reduce(value * w[bit])
        for i, j, table in edges:
            value = arithmetic.reduce(value * table[assignment[i]][assignment[j]])
        parent_state = assignment[core_index[root]]
        answer[parent_state] = arithmetic.reduce(answer[parent_state] + value)
    return tuple(answer)


def contract(unary, edges, *, modulus=None, cap=None, stats=None):
    """Contract unary and pair tables, optionally accumulating BlockStats.

    Vertices are numbered 0,...,len(unary)-1. Disconnected components, isolated
    variables, empty graphs, parallel factors, and self-pairs are supported.
    """
    arithmetic = _Arithmetic(modulus, cap)
    if stats is None:
        stats = BlockStats()
    weights = [tuple(arithmetic.reduce(x) for x in row) for row in unary]
    d = len(weights[0]) if weights else 1
    if d == 0 or any(len(row) != d for row in weights):
        raise ValueError("all unary factors need the same positive length")
    n = len(weights)
    adj = [{} for _ in range(n)]
    for u, v, raw_table in edges:
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError("vertex index outside the model")
        table = tuple(tuple(arithmetic.reduce(x) for x in row) for row in raw_table)
        if len(table) != d or any(len(row) != d for row in table):
            raise ValueError("each pair table must match the alphabet")
        if u == v:
            weights[u] = arithmetic.vector_product(weights[u],
                                                   tuple(table[i][i] for i in range(d)))
        else:
            _add_pair(adj, u, v, table, arithmetic)

    blocks = _blocks(adj)
    block_vertices = [set(v for edge in block for v in edge) for block in blocks]
    incident = [[] for _ in weights]
    for b, vertices in enumerate(block_vertices):
        for v in vertices:
            incident[v].append(b)
    stats.blocks += len(blocks)

    # The incidence graph of blocks and their vertices is a forest, including
    # ordinary non-articulation vertices as leaves. Collect one parent for each
    # block; reversing discovery order computes children before their parent.
    unseen = [True] * n
    answer = 1
    for root in range(n):
        if not unseen[root]:
            continue
        unseen[root] = False
        pending = [(root, -1)]
        order = []
        while pending:
            u, prev_block = pending.pop()
            for b in incident[u]:
                if b == prev_block:
                    continue
                order.append((b, u))
                for v in block_vertices[b]:
                    if v != u:
                        unseen[v] = False
                        pending.append((v, b))
        for b, u in reversed(order):
            block = blocks[b]
            if len(block) == 1:
                a, z = block[0]
                child = a if z == u else z
                message = _into_neighbor(weights[child], adj[u][child], arithmetic)
            else:
                vertices = block_vertices[b]
                rank = len(block) - len(vertices) + 1
                stats.cyclic_blocks += 1
                stats.max_block_rank = max(stats.max_block_rank, rank)
                message = _cyclic_message(block, u, weights, adj, vertices,
                                          arithmetic, stats)
            weights[u] = arithmetic.vector_product(weights[u], message)
        answer = arithmetic.reduce(answer * sum(weights[root]))
    return answer
