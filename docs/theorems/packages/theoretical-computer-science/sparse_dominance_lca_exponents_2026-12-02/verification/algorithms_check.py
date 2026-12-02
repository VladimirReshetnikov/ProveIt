#!/usr/bin/env python3
"""Correctness checks for the three algorithms analysed in the paper.

Dense rectangular matrix products are a black box (`dense_product`), which
records the dimensions it is called with; everything else follows the proofs.

  (1) Section 3: sparse matrix multiplication by the heavy/light split;
      Lemma 3.1 (the light part costs at most m_A m_B / (4 l) scalar products),
      including an instance family on which the constant 1/4 is attained.
  (2) Section 4: dominance products by bucketing and ONE rectangular product
      of format n x (g n) x n; ties are handled as in the paper.
  (3) Section 5: minimum witnesses by blocks of inner indices, and all-pairs
      lowest common ancestors in DAGs.
Pure Python, no dependencies; fixed seeds.
"""
import random

CALLS = []


def dense_product(X, Y):
    """Black box: product of a p x q and a q x r matrix (lists of rows)."""
    p, q, r = len(X), len(Y), len(Y[0]) if Y else 0
    CALLS.append((p, q, r))
    Yt = list(zip(*Y)) if Y else []
    return [[sum(a * b for a, b in zip(row, col)) for col in Yt] for row in X]


# ------------------------------------------------------------- (1) sparse
def sparse_product(n, A, B, ell):
    """A, B: dicts {(i, k): value}.  Returns (C as dict, light cost)."""
    colA = [[] for _ in range(n)]
    rowB = [[] for _ in range(n)]
    for (i, k), v in A.items():
        colA[k].append((i, v))
    for (k, j), v in B.items():
        rowB[k].append((j, v))
    order = sorted(range(n), key=lambda k: -len(colA[k]) * len(rowB[k]))
    heavy, light = order[:ell], order[ell:]
    C = {}
    if heavy:
        X = [[0] * len(heavy) for _ in range(n)]
        Y = [[0] * n for _ in heavy]
        for t, k in enumerate(heavy):
            for i, v in colA[k]:
                X[i][t] = v
            for j, v in rowB[k]:
                Y[t][j] = v
        D = dense_product(X, Y)
        for i in range(n):
            for j in range(n):
                if D[i][j]:
                    C[(i, j)] = D[i][j]
    cost = 0
    for k in light:
        for i, a in colA[k]:
            for j, b in rowB[k]:
                cost += 1
                C[(i, j)] = C.get((i, j), 0) + a * b
    return {key: v for key, v in C.items() if v}, cost


def check_sparse(rng):
    worst = 0.0
    for trial in range(400):
        n = rng.randint(2, 14)
        skew = rng.choice([0.5, 1.0, 3.0])                   # uneven column weights
        w = [rng.random() ** skew for _ in range(n)]
        A = {(rng.randrange(n), rng.choices(range(n), w)[0]): rng.randint(-5, 5)
             for _ in range(rng.randint(1, n * n))}
        B = {(rng.choices(range(n), w)[0], rng.randrange(n)): rng.randint(-5, 5)
             for _ in range(rng.randint(1, n * n))}
        A = {k: v for k, v in A.items() if v}
        B = {k: v for k, v in B.items() if v}
        ref = {}
        for (i, k), a in A.items():
            for (k2, j), b in B.items():
                if k == k2:
                    ref[(i, j)] = ref.get((i, j), 0) + a * b
        ref = {key: v for key, v in ref.items() if v}
        for ell in {0, 1, n // 2, n}:
            C, cost = sparse_product(n, A, B, ell)
            assert C == ref
            if ell:
                assert 4 * cost * ell <= len(A) * len(B), (cost, ell, len(A), len(B))
                if len(A) * len(B):
                    worst = max(worst, 4 * cost * ell / (len(A) * len(B)))
            if ell == n:
                assert cost == 0
    # extremal family: 2l inner indices, each with c nonzeros in A and in B
    for ell, c in ((1, 3), (2, 2), (3, 4)):
        n = max(2 * ell, c)
        A = {(i, k): 1 for k in range(2 * ell) for i in range(c)}
        B = {(k, j): 1 for k in range(2 * ell) for j in range(c)}
        _, cost = sparse_product(n, A, B, ell)
        assert 4 * cost * ell == len(A) * len(B)
    print(f'(1) sparse product: 400 instances x 4 splits correct; '
          f'4 l * (light cost) / (m_A m_B) <= {worst:.3f} on random inputs, = 1 on the extremal family')


# ---------------------------------------------------------- (2) dominance
def dominance(A, B, g):
    """C[i][j] = #{k : A[i][k] <= B[k][j]} with g buckets per coordinate."""
    n = len(A)
    size = -(-2 * n // g)                                    # ceil(2n / g)
    nb = -(-2 * n // size)
    X = [[0] * (nb * n) for _ in range(n)]
    Y = [[0] * n for _ in range(nb * n)]
    C = [[0] * n for _ in range(n)]
    same = 0
    for k in range(n):
        items = [(A[i][k], 0, i) for i in range(n)] + [(B[k][j], 1, j) for j in range(n)]
        items.sort()                                         # ties: A-items first
        for b in range(nb):
            chunk = items[b * size:(b + 1) * size]
            for pos, (_, kind, idx) in enumerate(chunk):
                if kind == 0:
                    X[idx][b * n + k] = 1
                    for (_, kind2, idx2) in chunk[pos + 1:]:  # same bucket, later rank
                        same += 1
                        if kind2 == 1:
                            C[idx][idx2] += 1
                else:
                    for bb in range(b):                      # B-item lies in a bucket > bb
                        Y[bb * n + k][idx] = 1
    D = dense_product(X, Y)
    return [[C[i][j] + D[i][j] for j in range(n)] for i in range(n)], same


def check_dominance(rng):
    for trial in range(250):
        n = rng.randint(1, 9)
        vals = rng.choice([3, 10, 1000])                     # small ranges force ties
        A = [[rng.randrange(vals) for _ in range(n)] for _ in range(n)]
        B = [[rng.randrange(vals) for _ in range(n)] for _ in range(n)]
        ref = [[sum(1 for k in range(n) if A[i][k] <= B[k][j]) for j in range(n)] for i in range(n)]
        for g in {1, 2, max(1, n // 2), n, 2 * n}:
            CALLS.clear()
            C, same = dominance(A, B, g)
            assert C == ref, (A, B, g)
            assert len(CALLS) == 1 and CALLS[0][0] == n and CALLS[0][2] == n
            assert CALLS[0][1] <= (g + 1) * n
            size = -(-2 * n // g)
            assert same <= n * (2 * n) * size                # at most n^3/g order comparisons
    print('(2) dominance product: 250 instances x 5 bucket counts correct, one rectangular product each')


# -------------------------------------------------- (3) witnesses and LCA
def min_witness(A, B, ell):
    """W[i][j] = least k with A[i][k] = B[k][j] = 1, or None."""
    n = len(A)
    blocks = [list(range(s, min(n, s + ell))) for s in range(0, n, ell)]
    prods = []
    for blk in blocks:
        X = [[A[i][k] for k in blk] for i in range(n)]
        Y = [[B[k][j] for j in range(n)] for k in blk]
        prods.append(dense_product(X, Y))
    W = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for blk, P in zip(blocks, prods):
                if P[i][j]:
                    W[i][j] = next(k for k in blk if A[i][k] and B[k][j])
                    break
    return W


def all_pairs_lca(n, edges, ell):
    """Vertices 0..n-1 are in topological order (edges u -> v with u < v)."""
    anc = [[1 if i == j else 0 for j in range(n)] for i in range(n)]   # anc[k][v]: k reaches v
    for v in range(n):
        for u in range(v):
            if (u, v) in edges:
                for k in range(n):
                    if anc[k][u]:
                        anc[k][v] = 1
    # maximum witness = minimum witness after reversing the inner order
    A = [[anc[n - 1 - k][u] for k in range(n)] for u in range(n)]      # A[u][k']
    B = [[anc[n - 1 - k][v] for v in range(n)] for k in range(n)]      # B[k'][v]
    W = min_witness(A, B, ell)
    return anc, [[None if W[u][v] is None else n - 1 - W[u][v] for v in range(n)] for u in range(n)]


def check_witness_and_lca(rng):
    for trial in range(250):
        n = rng.randint(1, 10)
        dens = rng.choice([0.1, 0.3, 0.7])
        A = [[int(rng.random() < dens) for _ in range(n)] for _ in range(n)]
        B = [[int(rng.random() < dens) for _ in range(n)] for _ in range(n)]
        ref = [[next((k for k in range(n) if A[i][k] and B[k][j]), None) for j in range(n)] for i in range(n)]
        for ell in {1, 2, max(1, int(n ** 0.5)), n}:
            CALLS.clear()
            assert min_witness(A, B, ell) == ref
            assert len(CALLS) == -(-n // ell) and all(c[1] <= ell for c in CALLS)
    cnt = 0
    for trial in range(250):
        n = rng.randint(1, 11)
        dens = rng.choice([0.1, 0.25, 0.5])
        edges = {(u, v) for v in range(n) for u in range(v) if rng.random() < dens}
        anc, L = all_pairs_lca(n, edges, max(1, int(n ** 0.5)))
        for u in range(n):
            for v in range(n):
                common = [k for k in range(n) if anc[k][u] and anc[k][v]]
                if not common:
                    assert L[u][v] is None
                    continue
                w = L[u][v]
                assert w in common
                # no other common ancestor is a descendant of w
                assert not any(k != w and anc[w][k] for k in common)
                cnt += 1
    print(f'(3) minimum witnesses: 250 instances x 4 block sizes correct; '
          f'LCA: {cnt} pairs in 250 random DAGs verified against the definition')


if __name__ == '__main__':
    rng = random.Random(94)
    check_sparse(rng)
    check_dominance(rng)
    check_witness_and_lca(rng)
    print('OK')
