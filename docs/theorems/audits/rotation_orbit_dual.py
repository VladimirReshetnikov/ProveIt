"""Audit companion to 2026-12-03-rotation-orbit-ramsey.md. Usage: py -I rotation_orbit_dual.py

Independent implementation of the second-order dual test for the k-phase rotation orbit.

Both packages (independent_rotation_ramsey_sharp_thresholds, independent_phase_ramsey_exact_threshold)
reduce Ramsey-ness of A_S, under the imported family-172 classification, to the dual system on
symmetric k x k matrices F(t) with entries in span{t^n : n in S}:

    F(lam_q) = 0                       for all q in D+D,
    F'(lam_q) d = 0  (all k rows)      for d in E_q,

with E_0 = L^k, E_{+-e_i} = L e_i, E_{+-2e_i} = 0, E_{s e_i + t e_j} = L (s e_i - t e_j).
Zero kernel => Ramsey (|S| >= 2k+1).  A kernel element with sum_i w_i^2 F_ii''(1) != 0 and
|S| >= Q+2k => non-Ramsey.

Everything is done mod a prime p with the formal phases x specialized to given residues.
A zero kernel at one specialization certifies zero kernel over L = K(x) (a nonzero minor).
A nonzero kernel at a random specialization is (probabilistic) evidence of the generic kernel.

The flag `third_rows=False` drops the cross-node rows r not in {i, j}: this is the reduced system
written in the exact-threshold paper's equation (Hconditions).
"""
import itertools, random, sys

P = 2**61 - 1


def inv(a):
    return pow(a % P, P - 2, P)


def rank(rows, ncols):
    rows = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = inv(rows[rk][c])
        rows[rk] = [v * iv % P for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def dual(k, S, x, w=None, third_rows=True):
    """Return (number of unknowns, rank of dual system, rank with trace functional appended)."""
    S = sorted(S)
    w = w or [1] * k
    pairs = [(i, j) for i in range(k) for j in range(i, k)]
    col = {}
    for pi, (i, j) in enumerate(pairs):
        for t, n in enumerate(S):
            col[(i, j, t)] = pi * len(S) + t
    N = len(pairs) * len(S)

    def ent(r, s):
        return (min(r, s), max(r, s))

    def powr(lam, n):
        return pow(lam, n, P) if n >= 0 else pow(inv(lam), -n, P)

    def row_value(i, j, lam):
        r = [0] * N
        for t, n in enumerate(S):
            r[col[(i, j, t)]] = powr(lam, n)
        return r

    def row_deriv_combo(lam, coeffs):  # sum over entries (r,s) of coeff * (lam * F'_rs(lam))
        r = [0] * N
        for (a, b), c in coeffs.items():
            for t, n in enumerate(S):
                r[col[(a, b, t)]] = (r[col[(a, b, t)]] + c * n * powr(lam, n)) % P
        return r

    D = [tuple(0 for _ in range(k))]
    for i in range(k):
        for s in (1, -1):
            D.append(tuple(s if m == i else 0 for m in range(k)))
    QQ = sorted({tuple(a + b for a, b in zip(u, v)) for u in D for v in D})
    assert len(QQ) == 2 * k * k + 2 * k + 1

    def lam_of(q):
        v = 1
        for xi, e in zip(x, q):
            v = v * powr(xi, e) % P
        return v

    lams = [lam_of(q) for q in QQ]
    assert len(set(lams)) == len(QQ), 'specialization makes nodes collide'
    rows = []
    for q, lam in zip(QQ, lams):
        for (i, j) in pairs:
            rows.append(row_value(i, j, lam))
        nz = [m for m in range(k) if q[m]]
        if not nz:  # q = 0: F'(1) = 0
            for (i, j) in pairs:
                rows.append(row_deriv_combo(lam, {(i, j): 1}))
        elif len(nz) == 1 and abs(q[nz[0]]) == 1:  # axis node: column i of F' vanishes
            i = nz[0]
            for r in range(k):
                rows.append(row_deriv_combo(lam, {ent(r, i): 1}))
        elif len(nz) == 2:  # cross node q = s e_i + t e_j, d = s e_i - t e_j
            i, j = nz
            s, t = q[i], q[j]
            for r in range(k):
                if not third_rows and r not in (i, j):
                    continue
                c = {}
                for e, val in ((ent(r, i), s), (ent(r, j), -t)):
                    c[e] = (c.get(e, 0) + val) % P
                rows.append(row_deriv_combo(lam, c))
    rk = rank(rows, N)
    # trace functional  sum_i w_i^2 F_ii''(1) = sum_i w_i^2 sum_n n(n-1) c_{ii,n}
    T = [0] * N
    for i in range(k):
        for t, n in enumerate(S):
            T[col[(i, i, t)]] = w[i] ** 2 * n * (n - 1) % P
    rkT = rank(rows + [T], N)
    return N, rk, rkT


def verdict(k, S, x, **kw):
    N, rk, rkT = dual(k, S, x, **kw)
    ker = N - rk
    Q = 2 * k * k + 2 * k + 1
    if ker == 0:
        v = 'Ramsey (zero dual kernel, certified)'
    elif rkT > rk and len(S) >= Q + 2 * k:
        v = 'non-Ramsey (obstruction, generic-rank evidence)'
    else:
        v = 'undecided by the second-order test'
    return ker, rkT > rk, v


if __name__ == '__main__':
    random.seed(20261203)
    X = {2: [(2, 3), (random.randrange(2, P), random.randrange(2, P))],
         3: [(2, 3, 5), tuple(random.randrange(2, P) for _ in range(3))]}

    def show(label, k, S, **kw):
        out = [verdict(k, S, x, **kw) for x in X[k]]
        ker = '/'.join(str(o[0]) for o in out)
        print('  %-58s |S|=%2d kernel=%-5s obstruction=%-5s %s' % (label, len(S), ker, out[-1][1], out[-1][2]))

    for k in (2, 3):
        Q = 2 * k * k + 2 * k + 1
        g = Q + 4 * k - 3
        print('k=%d  Q=%d  sharp-thresholds g_k=%d   exact-threshold claims: symmetric Q+2k+2=%d non-Ramsey, all >= %d non-Ramsey'
              % (k, Q, g, Q + 2 * k + 2, Q + max(2 * k + 2, 9)))
        half = (Q + 2 * k + 2) // 2
        show('centrally symmetric -%d..%d (exact paper: non-Ramsey)' % (half, half), k, range(-half, half + 1))
        show('same, WITHOUT third-row cross conditions', k, range(-half, half + 1), third_rows=False)
        show('consecutive 0..%d (= g_k points)' % (g - 1), k, range(g))
        show('consecutive 0..%d (g_k+1 points, AP)' % g, k, range(g + 1))
        for j in (1, g // 2, g):
            show('0..%d minus %d (interior deletion, g_k+1 points)' % (g + 1, j), k, [n for n in range(g + 2) if n != j])
        show('consecutive 0..%d (g_k+2 points)' % (g + 1), k, range(g + 2))
        for trial in range(3):
            S = sorted(random.sample(range(-60, 61), g))
            show('random %d-subset of [-60,60] (#%d)' % (g, trial + 1), k, S)
        for trial in range(2):
            S = sorted(random.sample(range(-60, 61), g + 2))
            show('random %d-subset of [-60,60] (#%d)' % (g + 2, trial + 1), k, S)
        print()
    if '--k4' in sys.argv:  # slower: about 500 unknowns
        for label, S in (('centrally symmetric -25..25', range(-25, 26)), ('consecutive 0..53', range(54))):
            ker, obs, v = verdict(4, list(S), (2, 3, 5, 7))
            print('k=4  %s |S|=%d kernel=%d obstruction=%s %s' % (label, len(S), ker, obs, v))
