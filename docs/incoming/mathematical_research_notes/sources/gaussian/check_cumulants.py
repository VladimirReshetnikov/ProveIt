"""Exact finite checks for stationary-cumulants.tex. Requires Python 3.9+."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, prod

from build_covariance import PORT_EDGES, construct, golomb_ruler

def adjacency(n, edges):
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    return neighbors


def port_paths():
    neighbors = adjacency(10, PORT_EDGES)
    counts = Counter()

    def visit(path):
        if len(path) == 10:
            if path[-1] in (0, 1, 2):
                counts[path[-1]] += 1
            return
        for vertex in neighbors[path[-1]]:
            if vertex not in path:
                visit(path + (vertex,))

    visit((6,))
    return [counts[i] for i in range(3)]


def directed_cycle_sum(matrix):
    n = len(matrix)
    total = 0
    for tail in permutations(range(1, n)):
        tour = (0,) + tail + (0,)
        total += prod(matrix[a][b] for a, b in zip(tour, tour[1:]))
    return total


def count_sparse_directed(graph):
    """Return weights of directed Hamiltonian cycles anchored at vertex 0."""
    def visit(u, used):
        if len(used) == len(graph):
            return graph[u].get(0, 0)
        return sum(w * visit(v, used | {v}) for v, w in graph[u].items()
                   if v not in used)
    return visit(0, {0})


def check_split():
    # One indegree-four vertex with incoming arcs of unequal weights.
    graph = [{v: 1 + 3*u + v for v in range(5) if u != v} for u in range(5)]
    original = count_sparse_directed(graph)
    new = [dict(row) for row in graph] + [{}, {}]
    for u in range(1, 5):
        new[u][5 if u <= 2 else 6] = new[u].pop(0)
    new[5] = {6: 1, 0: 1}
    new[6] = {5: 1, 0: 1}
    assert count_sparse_directed(new) == original


def gadget_covariance(x):
    m = len(x)
    n = 3*m
    times = golomb_ruler(n)
    lags = {0: Fraction(1)}
    for i in range(m):
        for a, b in [(3*i, 3*i+1), (3*i+1, 3*i+2)]:
            lags[abs(times[a]-times[b])] = Fraction(1, 128)
        for j in range(m):
            if i != j:
                lag = abs(times[3*i+2]-times[3*j])
                lags[lag] = Fraction(x[i][j], 128)
    # Here 1/128 is a convenient stationary scale at small order. The
    # symbolic identity is homogeneous, so it tests every scale in the theorem.
    assert 2*sum(abs(v) for k, v in lags.items() if k) < 1
    return [[lags.get(abs(a-b), 0) for b in times] for a in times]


def wick_cumulant(cov):
    """Isserlis pairing recurrence, then classical moment–cumulant inversion."""
    n = len(cov)

    @lru_cache(None)
    def paired(indices):
        if not indices:
            return 1
        u = indices[0]
        return sum(cov[u][v] * paired(indices[1:j] + indices[j+1:])
                   for j, v in enumerate(indices[1:], start=1) if cov[u][v])

    @lru_cache(None)
    def moment(mask):
        expanded = tuple(i for i in range(n) if mask & (1 << i)
                         for _ in range(2))
        return Fraction(paired(expanded), 2**mask.bit_count())

    @lru_cache(None)
    def cumulant(mask):
        root_bit = mask & -mask
        answer = moment(mask)
        block = (mask-1) & mask
        while block:
            if root_bit & block:
                answer -= cumulant(block)*moment(mask ^ block)
            block = (block-1) & mask
        return answer

    return cumulant((1 << n)-1)


def check_cycle_domination():
    """Compare exact CDFs on every 3x3 matrix with entries 1 or 2."""
    def comparison_cdf(theta):
        law = [Fraction(1)]
        for q in (1, 2, 3):
            chance = theta/(q-1+theta)
            updated = [Fraction(0)]*(len(law)+1)
            for k, mass in enumerate(law):
                updated[k] += mass*(1-chance)
                updated[k+1] += mass*chance
            law = updated
        return [sum(law[:k+1]) for k in range(4)]

    for mask in range(512):
        a = [[1+((mask >> (3*i+j)) & 1) for j in range(3)] for i in range(3)]
        ratio = max(Fraction(a[i][j]*a[k][ell], a[i][ell]*a[k][j])
                    for i in range(3) for j in range(3)
                    for k in range(3) for ell in range(3))
        masses = [0]*4
        for perm in permutations(range(3)):
            count = 0
            seen = set()
            for start in range(3):
                if start in seen:
                    continue
                count += 1
                u = start
                while u not in seen:
                    seen.add(u)
                    u = perm[u]
            masses[count] += prod(a[i][perm[i]] for i in range(3))
        observed = [Fraction(sum(masses[:k+1]),sum(masses)) for k in range(4)]
        lower, upper = comparison_cdf(ratio), comparison_cdf(1/ratio)
        assert all(lo <= value <= hi for lo, value, hi in zip(lower, observed, upper))


def main():
    check_cycle_domination()
    assert port_paths() == [1, 2, 1]
    check_split()
    for n in range(3, 80):
        times = golomb_ruler(n)
        differences = [b-a for i, a in enumerate(times) for b in times[i+1:]]
        assert len(differences) == len(set(differences))
        assert times[-1] < 4*n*n
    for x in ([[0, 1, 0], [0, 0, 1], [1, 0, 0]],
              [[0, 2, 1], [4, 0, 3], [5, 2, 0]],
              [[0, 2, 0], [4, 0, 0], [5, 2, 0]]):
        estimated = wick_cumulant(gadget_covariance(x))
        assert estimated * 128**9 == directed_cycle_sum(x)
    x = [[0, 1, Fraction(1, 2)], [Fraction(3, 4), 0, 1], [1, 1, 0]]
    marks, lags, attenuation, graph = construct(x)
    cov_graph = [{j: lags[abs(marks[i]-marks[j])] for j in row}
                 for i, row in enumerate(graph)]
    assert count_sparse_directed(cov_graph)/2 == attenuation*directed_cycle_sum(x)
    assert all(Fraction(1, 128) <= lags[d]*4**d <= Fraction(1, 16)
               for d in lags if d)
    for m in (4, 5):
        marks, lags, attenuation, graph = construct([[1]*m for _ in range(m)])
        assert max(map(len, graph)) == 3
        assert len(marks) < 100*m*m and marks[-1] < 4*len(marks)**2
    a = [[0, 1, 1, 0], [1, 0, 1, 1], [1, 0, 0, 1], [1, 1, 1, 0]]
    m = len(a)
    def eval_at(j):
        return directed_cycle_sum([[(1+Fraction(j*v, m))/2 for v in row] for row in a])
    fd = sum((-1)**(m-j)*comb(m,j)*eval_at(j) for j in range(m+1))
    assert Fraction(2**m*m**m, factorial(m))*fd == directed_cycle_sum(a)
    print("Passed: port paths, split, 77 rulers, three Wick inversions,")
    print("the full bipartite covariance encoding, stationary graph construction")
    print("through order m=5, finite differences, and all 512 cycle-count tests.")


if __name__ == "__main__":
    main()
