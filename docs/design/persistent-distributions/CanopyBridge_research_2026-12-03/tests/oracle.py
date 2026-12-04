"""Independent dense and assignment-DP oracles; no CanopyBridge internals."""
from fractions import Fraction


def descendants(parent, vertex):
    answer = []
    for node in range(len(parent)):
        u = node
        while u != -1 and u != vertex:
            u = parent[u]
        if u == vertex:
            answer.append(node)
    return answer


def subtree_masses(parent, weights):
    result = [Fraction(0) for _ in parent]
    for node, weight in enumerate(weights):
        u = node
        while u != -1:
            result[u] += weight
            u = parent[u]
    return result


def dense_distance(parent, lengths, left, right, normalize=True):
    a, b = sum(left), sum(right)
    if normalize:
        if a <= 0 or b <= 0:
            raise ValueError("positive totals required")
        x = [Fraction(w, a) for w in left]
        y = [Fraction(w, b) for w in right]
    else:
        if a != b:
            raise ValueError("equal totals required")
        x, y = left, right
    sx, sy = subtree_masses(parent, x), subtree_masses(parent, y)
    return sum(lengths[v] * abs(sx[v] - sy[v])
               for v in range(len(parent)) if parent[v] != -1)


def vertex_distance(parent, lengths, u, v):
    ancestors = {}
    distance = Fraction(0)
    while u != -1:
        ancestors[u] = distance
        distance += lengths[u]
        u = parent[u]
    distance = Fraction(0)
    while v not in ancestors:
        distance += lengths[v]
        v = parent[v]
    return ancestors[v] + distance


def matching_distance(parent, lengths, left, right):
    """Exact minimum assignment of <= 9 integer mass units, via subset DP."""
    assert all(isinstance(w, int) and w >= 0 for w in left + right)
    x = [v for v, w in enumerate(left) for _ in range(w)]
    y = [v for v, w in enumerate(right) for _ in range(w)]
    assert len(x) == len(y) <= 9
    dp = {0: Fraction(0)}
    for u in x:
        nxt = {}
        for mask, value in dp.items():
            for j, v in enumerate(y):
                if not (mask >> j) & 1:
                    m = mask | (1 << j)
                    cost = value + vertex_distance(parent, lengths, u, v)
                    if m not in nxt or cost < nxt[m]:
                        nxt[m] = cost
        dp = nxt
    return dp.get((1 << len(y)) - 1, Fraction(0))


def dual_certificate(parent, lengths, left, right):
    """Explicit feasible potential and its exact objective, independently built."""
    a, b = sum(left), sum(right)
    d = [Fraction(x, a) - Fraction(y, b) for x, y in zip(left, right)]
    flow = subtree_masses(parent, d)
    phi = [None for _ in parent]
    root = parent.index(-1)
    phi[root] = Fraction(0)
    unresolved = set(range(len(parent))) - {root}
    while unresolved:
        ready = [v for v in unresolved if phi[parent[v]] is not None]
        assert ready, "parent array must describe a rooted tree"
        for v in ready:
            sgn = (flow[v] > 0) - (flow[v] < 0)
            phi[v] = phi[parent[v]] + lengths[v] * sgn
            unresolved.remove(v)
    objective = sum(p * delta for p, delta in zip(phi, d))
    return phi, flow, objective
