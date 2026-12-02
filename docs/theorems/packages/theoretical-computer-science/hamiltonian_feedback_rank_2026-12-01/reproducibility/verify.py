#!/usr/bin/env python3
"""Exact small-instance checks for the cyclerank Hamiltonian reduction.

This is a verification reference, not the claimed fast upstream algorithm.
It uses exhaustive enumeration for local pieces and the reduced kernel.
Only Python's standard library is needed. Run: python3 verify.py
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import json
import random
import time


def subsets(items, max_size=None):
    items = tuple(items)
    for k in range(len(items) + 1 if max_size is None else min(len(items), max_size) + 1):
        yield from combinations(items, k)


def permutation_sign(p):
    return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 else 1


def cycles(mapping):
    """Number of cycles of a permutation supplied as a dictionary."""
    seen = set()
    count = 0
    for v in mapping:
        if v in seen:
            continue
        count += 1
        w = v
        while w not in seen:
            seen.add(w)
            w = mapping[w]
    return count


def permanent(A):
    n = len(A)
    return sum((prod(A[i][p[i]] for i in range(n)) for p in permutations(range(n))), F(0))


def determinant(A):
    n = len(A)
    return sum((permutation_sign(p) * prod(A[i][p[i]] for i in range(n))
                for p in permutations(range(n))), F(0))


def prod(values):
    ans = F(1)
    for x in values:
        ans *= x
    return ans


def submatrix(A, rows, cols=None):
    if cols is None:
        cols = rows
    return [[A[i][j] for j in cols] for i in rows]


def matrix_from_factors(S, U, V):
    n = len(S)
    r = len(U[0]) if U else 0
    return [[S[i][j] + sum((U[i][a] * V[j][a] for a in range(r)), F(0))
             for j in range(n)] for i in range(n)]


def brute_hc(A):
    n = len(A)
    total = F(0)
    for p in permutations(range(n)):
        if cycles(dict(enumerate(p))) == 1:
            total += prod(A[i][p[i]] for i in range(n))
    return total


def signed_filter(A, root=0):
    n = len(A)
    return sum(((-1) ** len(B) * determinant(submatrix(A, B)) *
                permanent(submatrix(A, [i for i in range(n) if i not in B]))
                for B in subsets(i for i in range(n) if i != root)), F(0))


def sparse_partial_matchings(S, vertices):
    vertices = tuple(vertices)

    def rec(k, used_columns, selected):
        if k == len(vertices):
            yield tuple(selected)
            return
        i = vertices[k]
        yield from rec(k + 1, used_columns, selected)
        for j in vertices:
            if j not in used_columns and S[i][j]:
                used_columns.add(j)
                selected.append((i, j))
                yield from rec(k + 1, used_columns, selected)
                selected.pop()
                used_columns.remove(j)
    yield from rec(0, set(), [])


def product_of_linear_forms(rows, r):
    """Coefficient dictionary for a product of homogeneous linear forms."""
    p = {(0,) * r: F(1)}
    for row in rows:
        q = {}
        for alpha, coefficient in p.items():
            for a, weight in enumerate(row):
                if weight:
                    beta = list(alpha)
                    beta[a] += 1
                    beta = tuple(beta)
                    q[beta] = q.get(beta, F(0)) + coefficient * weight
        p = q
    return p


def factorial_permanent(S, U, V, vertices=None):
    n = len(S)
    r = len(U[0]) if U else 0
    R = tuple(range(n) if vertices is None else vertices)
    answer = F(0)
    for M in sparse_partial_matchings(S, R):
        rowset = {i for i, _ in M}
        colset = {j for _, j in M}
        px = product_of_linear_forms([U[i] for i in R if i not in rowset], r)
        py = product_of_linear_forms([V[j] for j in R if j not in colset], r)
        pairing = sum((cx * py.get(alpha, 0) * prod(factorial(a) for a in alpha)
                       for alpha, cx in px.items()), F(0))
        answer += prod(S[i][j] for i, j in M) * pairing
    return answer


def rank_truncated_hc(S, U, V, root=0):
    n = len(S)
    r = len(U[0]) if U else 0
    D = matrix_from_factors([[F(0)] * n for _ in range(n)], U, V)
    red_cache = {}
    answer = F(0)
    for B in subsets(i for i in range(n) if i != root):
        R = tuple(i for i in range(n) if i not in B)
        red_cache.setdefault(R, factorial_permanent(S, U, V, R))
        blue_sum = F(0)
        for I in subsets(B, r):
            for J in combinations(B, len(I)):
                minor = determinant(submatrix(D, I, J))
                if not minor:
                    continue
                rem_rows = [i for i in B if i not in I]
                rem_cols = [j for j in B if j not in J]
                fixed = dict(zip(I, J))
                for image in permutations(rem_cols):
                    tau = dict(zip(rem_rows, image))
                    weight = prod(S[i][j] for i, j in tau.items())
                    if not weight:
                        continue
                    pi = fixed | tau
                    # (-1)^|B| sign(pi) equals (-1) per blue cycle.
                    blue_sum += minor * weight * ((-1) ** cycles(pi))
        answer += blue_sum * red_cache[R]
    return answer


def support_arcs(S):
    return [(i, j) for i in range(len(S)) for j in range(len(S)) if S[i][j]]


def local_core_weight(core, red_arcs, blue_arcs, u, v, root, forced):
    """Check colors and degrees; return monomers times blue cycle sign."""
    rout = {i: 0 for i in core}
    rin = {i: 0 for i in core}
    bout = {i: [] for i in core}
    bin_ = {i: [] for i in core}
    for a, b in red_arcs:
        if a in rout:
            rout[a] += 1
        if b in rin:
            rin[b] += 1
    for a, b in blue_arcs:
        if a in bout:
            bout[a].append(b)
        if b in bin_:
            bin_[b].append(a)
    weight = F(1)
    mapping = {}
    for i in core:
        blue = bool(bout[i] or bin_[i] or i in forced)
        if blue:
            if i == root or rout[i] or rin[i] or len(bout[i]) != 1 or len(bin_[i]) != 1:
                return F(0)
            mapping[i] = bout[i][0]
        else:
            if rout[i] > 1 or rin[i] > 1:
                return F(0)
            if not rout[i]:
                weight *= u[i]
            if not rin[i]:
                weight *= v[i]
    if any(j not in mapping for j in mapping.values()):
        raise AssertionError("Blue virtual arcs must form a permutation on core vertices")
    return weight * ((-1) ** cycles(mapping))


def full_gas(S, u, v, I=(), J=(), root=0):
    """Q_{I,J}(x,y), evaluated at u_i=U_i x and v_i=V_i y."""
    arcs = support_arcs(S)
    forced = set(I) | set(J)
    artificial = list(zip(sorted(I), sorted(J)))
    answer = F(0)
    for labels in product(range(3), repeat=len(arcs)):
        red = [arc for arc, label in zip(arcs, labels) if label == 1]
        blue = artificial + [arc for arc, label in zip(arcs, labels) if label == 2]
        factor = local_core_weight(set(range(len(S))), red, blue, u, v, root, forced)
        if factor:
            factor *= prod(S[i][j] for (i, j), label in zip(arcs, labels) if label)
            answer += factor
    return answer


def connected_components(vertices, adjacency):
    unseen = set(vertices)
    while unseen:
        start = min(unseen)
        seen = {start}
        stack = [start]
        unseen.remove(start)
        while stack:
            a = stack.pop()
            for b in adjacency[a]:
                if b in unseen:
                    unseen.remove(b)
                    seen.add(b)
                    stack.append(b)
        yield seen


def kernel_core(S, protected):
    """Leaf peeling, branching vertices, and one anchor per bare cycle."""
    n = len(S)
    adj = [set() for _ in range(n)]
    for i, j in support_arcs(S):
        if i != j:
            adj[i].add(j)
            adj[j].add(i)
    active = set(range(n))
    queue = [i for i in active if i not in protected and len(adj[i]) <= 1]
    while queue:
        i = queue.pop()
        if i not in active or i in protected or len(adj[i] & active) > 1:
            continue
        active.remove(i)
        for j in adj[i] & active:
            if j not in protected and len(adj[j] & active) <= 1:
                queue.append(j)
    core = set(protected) | {i for i in active if len(adj[i] & active) >= 3}
    for C in connected_components(active, adj):
        if not C & core:
            core.add(min(C))
    pieces = list(connected_components(set(range(n)) - core, adj))
    for P in pieces:
        boundary_edges = {(min(a, b), max(a, b)) for a in P for b in adj[a] if b in core}
        assert len(boundary_edges) <= 2, (core, P, boundary_edges)
    m = sum(len(a) for a in adj) // 2
    c = len(list(connected_components(set(range(n)), adj)))
    beta = m - n + c
    # A deliberately conservative bound; components with no protected vertex
    # that are trees disappear completely.
    assert len(core) <= 3 * len(protected) + 5 * beta
    return core, pieces, beta


def piece_table(S, internal, core, u, v):
    """A finite routing table. Stubs retain arc identities at the boundary.

    Signature: ((arc, color) boundary selections, (incoming arc, outgoing arc)
    blue path pairings). Closed internal blue cycles contribute their sign.
    """
    arcs = [arc for arc in support_arcs(S) if arc[0] in internal or arc[1] in internal]
    table = {}
    for labels in product(range(3), repeat=len(arcs)):
        red = [a for a, z in zip(arcs, labels) if z == 1]
        blue = [a for a, z in zip(arcs, labels) if z == 2]
        rin = {i: 0 for i in internal}
        rout = {i: 0 for i in internal}
        bi = {i: [] for i in internal}
        bo = {i: [] for i in internal}
        for a, b in red:
            if a in internal:
                rout[a] += 1
            if b in internal:
                rin[b] += 1
        for a, b in blue:
            if a in internal:
                bo[a].append((a, b))
            if b in internal:
                bi[b].append((a, b))
        weight = prod(S[i][j] for (i, j), z in zip(arcs, labels) if z)
        blue_vertices = set()
        valid = True
        for i in internal:
            if bo[i] or bi[i]:
                blue_vertices.add(i)
                if len(bo[i]) != 1 or len(bi[i]) != 1 or rout[i] or rin[i]:
                    valid = False
                    break
            else:
                if rout[i] > 1 or rin[i] > 1:
                    valid = False
                    break
                if not rout[i]:
                    weight *= u[i]
                if not rin[i]:
                    weight *= v[i]
        if not valid or not weight:
            continue
        pairings = []
        visited = set()
        for entry in blue:
            if entry[0] not in core:
                continue
            a = entry[1]
            while a in internal:
                assert a not in visited
                visited.add(a)
                exit_arc = bo[a][0]
                a = exit_arc[1]
            pairings.append((entry, exit_arc))
        internal_cycles = 0
        for i in blue_vertices - visited:
            if i in visited:
                continue
            internal_cycles += 1
            a = i
            while a not in visited:
                visited.add(a)
                a = bo[a][0][1]
                assert a in internal
        boundary = tuple(sorted((arc, z) for arc, z in zip(arcs, labels)
                                if z and (arc[0] in core or arc[1] in core)))
        signature = (boundary, tuple(sorted(pairings)))
        table[signature] = table.get(signature, F(0)) + weight * ((-1) ** internal_cycles)
    return {signature: weight for signature, weight in table.items() if weight}


def kernel_gas(S, u, v, I=(), J=(), root=0, stats=None):
    protected = {root} | set(I) | set(J)
    core, pieces, beta = kernel_core(S, protected)
    tables = [piece_table(S, P, core, u, v) for P in pieces]
    direct = [(i, j) for i, j in support_arcs(S) if i in core and j in core]
    artificial = list(zip(sorted(I), sorted(J)))
    if stats is not None:
        stats.update(core_vertices=len(core), pieces=len(pieces), beta=beta,
                     maximum_piece_states=max((len(t) for t in tables), default=0),
                     direct_arcs=len(direct))
    if any(not t for t in tables):
        return F(0)
    answer = F(0)
    for entries in product(*(tuple(t.items()) for t in tables)):
        piece_weight = prod(weight for _, weight in entries)
        red_stubs = []
        blue_virtual = []
        for (boundary, pairings), _ in entries:
            red_stubs.extend(arc for arc, z in boundary if z == 1)
            blue_virtual.extend((entry[0], exit_arc[1]) for entry, exit_arc in pairings)
        for labels in product(range(3), repeat=len(direct)):
            red = red_stubs + [a for a, z in zip(direct, labels) if z == 1]
            blue = artificial + blue_virtual + [a for a, z in zip(direct, labels) if z == 2]
            weight = local_core_weight(core, red, blue, u, v, root, set(I) | set(J))
            if weight:
                answer += (piece_weight * weight *
                           prod(S[i][j] for (i, j), z in zip(direct, labels) if z))
    return answer


def make_matrix(n, arcs):
    S = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j, weight in arcs:
        S[i][j] = F(weight)
    return S


def verify_dart_sign(rng, trials=40):
    """Check block-transpose signs and the tail-local incoming factor.

    Objects are blue darts, grouped by the group of their heads. A local
    router maps an incoming dart d to an outgoing dart pi[d]. Its permutation
    arc ID is the target dart pi[d]. Thus the incoming factor at a group
    depends only on target darts and the groups of their tails.
    """
    for _ in range(trials):
        count = rng.randrange(1, 11)
        vertex_count = rng.randrange(1, 6)
        group_count = rng.randrange(1, 5)
        pi = list(range(count))
        rng.shuffle(pi)
        head = [rng.randrange(vertex_count) for _ in range(count)]
        tail = [None] * count
        for d, b in enumerate(pi):
            tail[b] = head[d]
        vertex_group = [rng.randrange(group_count) for _ in range(vertex_count)]
        groups = [vertex_group[head[d]] for d in range(count)]
        h = [[0] * group_count for _ in range(group_count)]
        aa = bb = 1
        for d, b in enumerate(pi):
            h[groups[d]][groups[b]] ^= 1
        for g in range(group_count):
            source = [d for d in range(count) if groups[d] == g]
            target = sorted(source, key=lambda d: (groups[pi[d]], pi[d]))
            aa *= permutation_sign([source.index(d) for d in target])
            incoming = [(d, b) for d, b in enumerate(pi) if groups[b] == g]
            incoming.sort(key=lambda db: (groups[db[0]], db[1]))
            bb *= permutation_sign([b for _, b in incoming])
            tail_local = sorted([b for b in range(count) if groups[b] == g],
                                key=lambda b: (vertex_group[tail[b]], b))
            assert tail_local == [b for _, b in incoming]
        inversions = sum(h[i][j] * h[ii][jj]
                         for i in range(group_count) for ii in range(i + 1, group_count)
                         for j in range(group_count) for jj in range(j))
        sign = (-1) ** inversions * aa * bb
        assert sign == permutation_sign(pi)
        assert (-1) ** count * sign == (-1) ** cycles(dict(enumerate(pi)))


def verify_marginals_and_paths(rng, trials=12):
    for _ in range(trials):
        n = rng.randrange(2, 6)
        A = [[F(rng.randrange(-2, 3), rng.randrange(1, 4)) for _ in range(n)] for _ in range(n)]
        i, j = rng.randrange(n), rng.randrange(n)
        changed = [row[:] for row in A]
        changed[i][j] += 1
        expected = sum((prod(A[a][p[a]] for a in range(n) if a != i)
                        for p in permutations(range(n))
                        if p[i] == j and cycles(dict(enumerate(p))) == 1), F(0))
        assert brute_hc(changed) - brute_hc(A) == expected
        start = [F(rng.randrange(-2, 3)) for _ in range(n)]
        end = [F(rng.randrange(-2, 3)) for _ in range(n)]
        augmented = [[F(0)] * (n + 1) for _ in range(n + 1)]
        for a in range(n):
            augmented[n][a] = start[a]
            augmented[a][n] = end[a]
            for b in range(n):
                augmented[a][b] = A[a][b]
        paths = sum((start[p[0]] * end[p[-1]] * prod(A[p[k]][p[k + 1]] for k in range(n - 1))
                     for p in permutations(range(n))), F(0))
        assert brute_hc(augmented) == paths


def run_checks():
    started = time.time()
    rng = random.Random(20261201)
    records = []
    algebra_cases = 0
    for n in range(1, 5):
        for r in range(3):
            for replicate in range(4):
                S = [[F(rng.randrange(-2, 3), rng.randrange(1, 4))
                      if rng.randrange(3) == 0 else F(0) for _ in range(n)] for _ in range(n)]
                if replicate == 0:
                    S = [[F(0)] * n for _ in range(n)]
                U = [[F(rng.randrange(-2, 3), rng.randrange(1, 3)) for _ in range(r)] for _ in range(n)]
                V = [[F(rng.randrange(-2, 3), rng.randrange(1, 3)) for _ in range(r)] for _ in range(n)]
                A = matrix_from_factors(S, U, V)
                expected = brute_hc(A)
                assert signed_filter(A) == expected, ("cycle_filter", n, r)
                assert factorial_permanent(S, U, V) == permanent(A), ("factorial", n, r)
                assert rank_truncated_hc(S, U, V) == expected, ("rank_filter", n, r)
                algebra_cases += 1
    records.append({"test": "Hamiltonian / signed-filter / rank-truncation / factorial identities",
                    "cases": algebra_cases, "status": "passed"})

    named = [
        ("pendant reciprocal dimer", 3, [(0, 1, 2), (1, 0, -3), (1, 2, 5), (2, 1, 7)], (), ()),
        ("corridor U-turns at both endpoints", 4,
         [(0, 1, 2), (1, 0, 3), (1, 2, -1), (2, 1, 5), (2, 3, 7), (3, 2, -2)], (3,), (3,)),
        ("pure directed cycle", 4, [(0, 1, 2), (1, 2, 3), (2, 3, 5), (3, 0, 7)], (), ()),
        ("unrooted cycle needs an anchor", 4, [(1, 2, 2), (2, 3, 3), (3, 1, 5)], (), ()),
        ("artificial parallel arc", 4, [(1, 2, 2), (2, 1, 3), (2, 3, -2), (3, 1, 5)], (1,), (2,)),
        ("artificial and sparse loops", 3, [(0, 0, -2), (1, 1, 7), (1, 2, 3), (2, 1, 5)], (1,), (1,)),
        ("rational signed tree", 4, [(0, 1, F(2, 3)), (1, 0, F(-3, 5)),
                                    (1, 2, F(4, 7)), (3, 1, F(-5, 11))], (), ()),
        ("isolated root and pure tree", 4, [(1, 2, 2), (2, 3, 3), (3, 2, -1)], (), ()),
        ("one vertex", 1, [(0, 0, -3)], (), ()),
        ("zero sparse matrix", 4, [], (1,), (1,)),
        ("incomplete artificial endpoints", 4, [], (1,), (2,)),
        ("two artificial blue cycles", 5, [(1, 2, 2), (2, 1, 3), (3, 4, -1), (4, 3, 7)], (1, 3), (2, 4)),
    ]
    kernel_cases = 0
    for name, n, arcs, I, J in named:
        S = make_matrix(n, arcs)
        u = [F(i + 2, i + 1) for i in range(n)]
        v = [F((-1) ** i * (i + 3), i + 2) for i in range(n)]
        stats = {}
        a, b = full_gas(S, u, v, I, J), kernel_gas(S, u, v, I, J, stats=stats)
        assert a == b, (name, a, b)
        records.append({"test": name, "status": "passed", "value": str(a), **stats})
        kernel_cases += 1
    for case in range(45):
        n = rng.randrange(2, 6)
        available = [(i, j) for i in range(n) for j in range(n)]
        selected = rng.sample(available, min(len(available), rng.randrange(0, 8)))
        S = make_matrix(n, [(i, j, F(rng.choice([-3, -2, -1, 1, 2, 3]), rng.randrange(1, 4)))
                            for i, j in selected])
        k = rng.randrange(min(2, n - 1) + 1)
        I = tuple(sorted(rng.sample(range(1, n), k)))
        J = tuple(sorted(rng.sample(range(1, n), k)))
        u = [F(rng.randrange(-3, 4), rng.randrange(1, 4)) for _ in range(n)]
        v = [F(rng.randrange(-3, 4), rng.randrange(1, 4)) for _ in range(n)]
        assert full_gas(S, u, v, I, J) == kernel_gas(S, u, v, I, J), ("random kernel", case)
        kernel_cases += 1
    records.append({"test": "Random exact full-gas versus contracted-kernel comparisons",
                    "cases": 45, "status": "passed"})

    # Exhaust every directed support on three vertices without loops. Each
    # support is tested with no artificial arcs and one nontrivial fixed arc.
    universe = [(i, j) for i in range(3) for j in range(3) if i != j]
    exhaustive = 0
    for mask in range(1 << len(universe)):
        S = make_matrix(3, [(i, j, (-1) ** (i + j) * (1 + i + j))
                            for a, (i, j) in enumerate(universe) if mask >> a & 1])
        for I, J in [((), ()), ((1,), (2,))]:
            u, v = [F(2), F(-1), F(3)], [F(-2), F(5), F(1, 2)]
            assert full_gas(S, u, v, I, J) == kernel_gas(S, u, v, I, J), ("exhaustive", mask, I, J)
            exhaustive += 1
    kernel_cases += exhaustive
    records.append({"test": "Every loopless directed support on three vertices",
                    "cases": exhaustive, "status": "passed"})

    # Force both blue U-turns in a standalone two-boundary corridor table.
    # The named whole-gas fixture above keeps its endpoint protected, so this
    # direct signature check is needed to exercise the noncrossing routing.
    S = make_matrix(4, [(0, 1, 2), (1, 0, 3), (1, 2, -1), (2, 1, 5),
                        (2, 3, 7), (3, 2, -2)])
    T = piece_table(S, {1, 2}, {0, 3}, [F(1)] * 4, [F(1)] * 4)
    signature = (tuple(sorted([((0, 1), 2), ((1, 0), 2), ((2, 3), 2), ((3, 2), 2)])),
                 tuple(sorted([((0, 1), (1, 0)), ((3, 2), (2, 3))])))
    assert T[signature] == S[0][1] * S[1][0] * S[2][3] * S[3][2]
    records.append({"test": "Standalone corridor with two simultaneous blue U-turns",
                    "status": "passed", "coefficient": str(T[signature])})
    verify_dart_sign(rng)
    records.append({"test": "Dart permutation, block transpose, and tail-local sign identities",
                    "cases": 40, "status": "passed"})
    verify_marginals_and_paths(rng)
    records.append({"test": "Rank-one edge perturbation and dummy-vertex path identities",
                    "cases": 12, "status": "passed"})
    return {"status": "all checks passed", "seed": 20261201,
            "algebra_cases": algebra_cases, "kernel_cases": kernel_cases,
            "elapsed_seconds": round(time.time() - started, 3),
            "scope": "Exact small-instance identities; no upstream fast algorithm implemented or timed.",
            "checks": records}


def main():
    result = run_checks()
    directory = Path(__file__).resolve().parent
    (directory / "verification_results.json").write_text(json.dumps(result, indent=2) + "\n")
    lines = [result["status"], result["scope"],
             f"Algebra cases: {result['algebra_cases']}",
             f"Kernel comparisons: {result['kernel_cases']}"]
    lines += [f"PASS {entry['test']}" for entry in result["checks"]]
    (directory / "verification_results.txt").write_text("\n".join(lines) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
