#!/usr/bin/env python3
"""Cross-check of Section 3 (two-sided max-plus systems and mean-payoff games).

For random small systems  A (x) x <= B (x) x  over R_max = R u {-inf} the script
compares three independent procedures:

  (1) the mean-payoff game of Definition 3.1; its value vector is computed by
      brute force (all positional strategies of Max, minimum cycle mean
      reachable for Min, Karp's algorithm in exact rational arithmetic);
  (2) a direct decision procedure for the existence of a FINITE solution that
      never looks at the game: the monotone iteration x <- min(x, T(x)) from
      x = 0, stopped by the a-priori range bound of Theorem 3.2(b);
  (3) the explicit solution of Theorem 3.2: shortest-walk potentials in the
      graph of an optimal positional strategy, re-substituted into the system.

In the parametric part the levels are scanned with procedure (2), and the game
criterion (1) is re-run at the threshold and half a unit below it.

It then checks Proposition 3.5: for the linear-fractional objective the set of
feasible levels lambda is a closed half-line with an integer endpoint when the
data are integers.  Pure Python, no dependencies.
"""
import random
from fractions import Fraction as Fr
from itertools import product

NEG = None  # -infinity


def tmax(row, x):
    vals = [a + xj for a, xj in zip(row, x) if a is not NEG and xj is not NEG]
    return max(vals) if vals else NEG


def leq(u, v):  # u <= v in R_max
    return u is NEG or (v is not NEG and u <= v)


def satisfies(A, B, x):
    return all(leq(tmax(a, x), tmax(b, x)) for a, b in zip(A, B))


# ------------------------------------------------------------------ the game
def build_game(A, B, general=False):
    """Definition 3.1.  Returns (owner, edges) with edges[v] = list of
    (successor, reward).  A row whose right-hand side is identically -inf has no
    action; it receives a loop of reward -1 (so its value is -1).  With
    general=False the function returns None in that case (no finite solution)."""
    rows = [(a, b) for a, b in zip(A, B) if any(e is not NEG for e in a)]
    if not general and any(all(e is NEG for e in b) for a, b in rows):
        return None
    n = len(A[0])
    owner, edges = {}, {}
    for j in range(n):
        v = ('c', j)
        owner[v] = 'min'
        edges[v] = [(('r', i), -a[j]) for i, (a, b) in enumerate(rows) if a[j] is not NEG]
        if not edges[v]:
            edges[v] = [(v, 0)]
    for i, (a, b) in enumerate(rows):
        v = ('r', i)
        owner[v] = 'max'
        edges[v] = [(('c', k), b[k]) for k in range(n) if b[k] is not NEG]
        if not edges[v]:
            edges[v] = [(v, Fr(-1))]
    return owner, edges


def min_cycle_mean_reachable(src, g):
    """g[v] = list of (u, w).  Minimum mean of a cycle reachable from src (Karp)."""
    reach, stack = {src}, [src]
    while stack:
        v = stack.pop()
        for u, _ in g[v]:
            if u not in reach:
                reach.add(u)
                stack.append(u)
    N = len(reach)
    INF = None
    D = [{v: INF for v in reach} for _ in range(N + 1)]
    D[0][src] = Fr(0)
    for k in range(1, N + 1):
        for v in reach:
            if D[k - 1][v] is INF:
                continue
            for u, w in g[v]:
                c = D[k - 1][v] + w
                if D[k][u] is INF or c < D[k][u]:
                    D[k][u] = c
    best = None
    for v in reach:
        if D[N][v] is INF:
            continue
        worst = max((D[N][v] - D[k][v]) / (N - k) for k in range(N) if D[k][v] is not INF)
        if best is None or worst < best:
            best = worst
    return best


def game_values(owner, edges):
    """Brute force: nu(v) = max over positional sigma of the minimum cycle mean
    reachable from v in G_sigma.  Also returns a sigma that is optimal everywhere."""
    maxv = [v for v in owner if owner[v] == 'max']
    best_val, best_sigma = None, None
    for choice in product(*[range(len(edges[v])) for v in maxv]):
        g = {v: (edges[v] if owner[v] == 'min' else None) for v in owner}
        for v, c in zip(maxv, choice):
            g[v] = [edges[v][c]]
        val = {v: min_cycle_mean_reachable(v, g) for v in owner}
        if best_val is None:
            best_val = dict(val)
        else:
            for v in owner:
                best_val[v] = max(best_val[v], val[v])
        if best_sigma is None or min(val.values()) > best_sigma[0]:
            best_sigma = (min(val.values()), g)
    return best_val, best_sigma


def potentials(g):
    """p(v) = minimum reward of a finite walk from v (empty walk allowed);
    requires that g has no negative cycle."""
    p = {v: Fr(0) for v in g}
    for _ in range(len(g) + 1):
        changed = False
        for v in g:
            for u, w in g[v]:
                if w + p[u] < p[v]:
                    p[v] = w + p[u]
                    changed = True
        if not changed:
            return p
    raise AssertionError('negative cycle')


# --------------------------------------------- game-free decision procedure
def feasible_by_iteration(A, B):
    """Finite solution exists?  Monotone iteration with the range bound."""
    n = len(A[0])
    finite = [abs(e) for M in (A, B) for r in M for e in r if e is not NEG]
    bound = 2 * (len(A) + n + 1) * (max(finite) if finite else 0) + 1
    x = [Fr(0)] * n
    while True:
        new = list(x)
        for a, b in zip(A, B):
            rhs = tmax(b, x)
            for j in range(n):
                if a[j] is NEG:
                    continue
                if rhs is NEG:
                    return False, None
                if rhs - a[j] < new[j]:
                    new[j] = rhs - a[j]
        if new == x:
            return True, x
        if min(new) < -bound:
            return False, None
        x = new


def greatest_solution(A, B):
    """Greatest x <= 0 in R_max^n with A(x)x <= B(x)x, by monotone iteration;
    a coordinate that falls below the range bound of Theorem 3.2(b) is -inf."""
    n = len(A[0])
    finite = [abs(e) for M in (A, B) for r in M for e in r if e is not NEG]
    bound = 2 * (len(A) + n + 1) * (max(finite) if finite else 0) + 1
    x = [Fr(0)] * n
    while True:
        new = list(x)
        for a, b in zip(A, B):
            rhs = tmax(b, x)
            for j in range(n):
                if a[j] is NEG or new[j] is NEG:
                    continue
                if rhs is NEG or rhs - a[j] < -bound:
                    new[j] = NEG
                elif rhs - a[j] < new[j]:
                    new[j] = rhs - a[j]
        if new == x:
            return x
        x = new


def support_by_game(A, B):
    """Theorem 3.2(a,b) over R_max: columns of nonnegative value, and the solution supported
    on them (shortest-walk potentials inside the winning region)."""
    owner, edges = build_game(A, B, general=True)
    maxv = [v for v in owner if owner[v] == 'max']
    val, _ = game_values(owner, edges)
    for choice in product(*[range(len(edges[v])) for v in maxv]):
        g = {v: (edges[v] if owner[v] == 'min' else None) for v in owner}
        for v, c in zip(maxv, choice):
            g[v] = [edges[v][c]]
        if all(min_cycle_mean_reachable(v, g) == val[v] for v in owner):
            break
    else:
        raise AssertionError('no uniformly optimal positional strategy')
    W = {v for v in owner if val[v] >= 0}
    gW = {v: [(u, w) for u, w in g[v] if u in W] for v in W}
    assert all(gW[v] for v in W) and all(u in W for v in W for u, _ in g[v])
    p = potentials(gW)
    n = len(A[0])
    return [p[('c', j)] if ('c', j) in W else NEG for j in range(n)]


def random_matrix(rng, m, n, W, pneg):
    return [[NEG if rng.random() < pneg else Fr(rng.randint(-W, W)) for _ in range(n)]
            for _ in range(m)]


def decide_by_game(A, B):
    G = build_game(A, B)
    if G is None:
        return False, None
    owner, edges = G
    val, (worst, g) = game_values(owner, edges)
    if min(val.values()) < 0:
        return False, None
    assert worst >= 0          # one positional strategy is good everywhere
    p = potentials(g)
    return True, [p[('c', j)] for j in range(len(A[0]))]


def main():
    rng = random.Random(380)
    stats = {'feasible': 0, 'infeasible': 0}
    for trial in range(1500):
        m, n = rng.randint(1, 4), rng.randint(1, 4)
        W = rng.choice([1, 2, 5])
        A = random_matrix(rng, m, n, W, rng.choice([0.0, 0.3, 0.6]))
        B = random_matrix(rng, m, n, W, rng.choice([0.0, 0.3, 0.6]))
        f_game, x = decide_by_game(A, B)
        f_iter, y = feasible_by_iteration(A, B)
        assert f_game == f_iter, (A, B, f_game, f_iter)
        if f_game:
            assert satisfies(A, B, x), (A, B, x)
            assert satisfies(A, B, y)
            stats['feasible'] += 1
        else:
            stats['infeasible'] += 1
    print('Theorem 3.2(a,b), finite solutions: game criterion == direct iteration on', sum(stats.values()),
          'systems', stats)

    # Theorem 3.2(a,b): solutions over R_max and their supports
    sizes = {}
    for trial in range(700):
        m, n = rng.randint(1, 3), rng.randint(1, 4)
        W = rng.choice([1, 3])
        A = random_matrix(rng, m, n, W, rng.choice([0.2, 0.5]))
        B = random_matrix(rng, m, n, W, rng.choice([0.2, 0.5, 0.8]))
        x = support_by_game(A, B)
        y = greatest_solution(A, B)
        assert satisfies(A, B, x) and satisfies(A, B, y), (A, B, x, y)
        sx = [e is not NEG for e in x]
        sy = [e is not NEG for e in y]
        assert sx == sy, (A, B, x, y)
        key = (sum(sx), n)
        sizes[key] = sizes.get(key, 0) + 1
    partial = sum(c for (k, n), c in sizes.items() if 0 < k < n)
    empty = sum(c for (k, n), c in sizes.items() if k == 0)
    print(f'Theorem 3.2(a,b), supports: winning columns == support of the greatest solution on 700 '
          f'systems ({partial} with a proper nonempty support, {empty} with only the trivial solution)')

    # Proposition 3.5: the feasible levels form [lambda*, oo) with lambda* integer
    checked = finite_opt = 0
    for trial in range(400):
        m, n = rng.randint(1, 3), rng.randint(2, 4)
        W = 3
        A = random_matrix(rng, m, n, W, 0.3)
        B = random_matrix(rng, m, n, W, 0.3)
        c = [NEG if rng.random() < 0.3 else Fr(rng.randint(-W, W)) for _ in range(n)]
        d = [NEG if rng.random() < 0.3 else Fr(rng.randint(-W, W)) for _ in range(n)]
        if all(e is NEG for e in c) or all(e is NEG for e in d):
            continue
        R = 2 * (m + n + 2) * W + 2
        levels = [Fr(k, 2) for k in range(-2 * R, 2 * R + 1)]
        feas = []
        for lam in levels:
            A2 = A + [c]
            B2 = B + [[NEG if e is NEG else e + lam for e in d]]
            feas.append(feasible_by_iteration(A2, B2)[0])
        assert feas == sorted(feas), 'feasibility must be monotone in lambda'
        checked += 1
        if feas[0] != feas[-1]:
            lam_star = levels[feas.index(True)]
            assert lam_star.denominator == 1, lam_star
            finite_opt += 1
            for lam in (lam_star - Fr(1, 2), lam_star):   # game criterion at the threshold
                B2 = B + [[NEG if e is NEG else e + lam for e in d]]
                assert decide_by_game(A + [c], B2)[0] == (lam == lam_star)
    print(f'Proposition 3.5: {checked} parametric families monotone; '
          f'{finite_opt} with a finite optimum, all optima integers')
    print('OK')


if __name__ == '__main__':
    main()
