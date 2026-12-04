"""Independent small-instance validator using residual min-cost flow.

Bellman--Ford successive shortest augmentations. This module uses neither
the tree formulas nor the persistent histograms. All quantities are integral.
"""


def mincost(demands, edges, shortcuts=()):
    """Minimum directed flow cost; b>0 means net supply.

    Tree edges are (u,v,w), with no capacity bound in either direction.
    Shortcuts are (u,v,forward_price,reverse_price,absolute_capacity).
    None means unbounded. Costs are nonnegative.
    """
    if sum(demands):
        raise ValueError("unbalanced supplies")
    n = len(demands)
    graph = [[] for _ in range(n + 2)]
    src, dst = n, n + 1
    units = sum(max(0, b) for b in demands)

    def arc(u, v, cap, cost):
        if not cap or u == v:
            return
        i, j = len(graph[u]), len(graph[v])
        graph[u].append([v, cap, cost, j])
        graph[v].append([u, 0, -cost, i])

    for u, b in enumerate(demands):
        if b > 0:
            arc(src, u, b, 0)
        elif b < 0:
            arc(u, dst, -b, 0)
    for u, v, w in edges:
        arc(u, v, units, w)
        arc(v, u, units, w)
    for u, v, price, reverse, capacity in shortcuts:
        bound = units if capacity is None else min(units, capacity)
        arc(u, v, bound, price)
        arc(v, u, bound, reverse)

    remaining, cost = units, 0
    while remaining:
        dist = [None] * (n + 2)
        prev = [None] * (n + 2)
        dist[src] = 0
        for _ in range(n + 1):
            changed = False
            for u, outgoing in enumerate(graph):
                if dist[u] is None:
                    continue
                for i, (v, cap, w, _) in enumerate(outgoing):
                    if not cap:
                        continue
                    new = dist[u] + w
                    if dist[v] is None or new < dist[v]:
                        dist[v] = new
                        prev[v] = (u, i)
                        changed = True
            if not changed:
                break
        if dist[dst] is None:
            raise ValueError("infeasible directed network")
        v, amount = dst, remaining
        while v != src:
            u, i = prev[v]
            amount = min(amount, graph[u][i][1])
            v = u
        v = dst
        while v != src:
            u, i = prev[v]
            edge = graph[u][i]
            edge[1] -= amount
            graph[v][edge[3]][1] += amount
            v = u
        cost += amount * dist[dst]
        remaining -= amount
    return cost
