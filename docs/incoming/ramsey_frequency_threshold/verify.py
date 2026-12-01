#!/usr/bin/env python3
"""Finite independent arithmetic checks accompanying the proof.

The universal rank and local-ring arguments are proved in the TeX manuscript.
These checks specialize the indeterminate x to 2; they are not a replacement
for the general proof, and do not test the upstream Ramsey criterion.
No dependencies beyond Python 3's standard library.
"""
from fractions import Fraction as F
from collections import defaultdict


def groups(fs):
    assert fs and all(f > 0 for f in fs) and len(set(fs)) == len(fs)
    D = sorted({0, *fs, *(-f for f in fs)})
    G = defaultdict(list)
    for a in D:
        for b in D:
            G[a + b].append((a, b))
    return dict(sorted(G.items()))


def labels(G):
    return [(q, j) for q, pairs in G.items() for j in range(min(2, len(pairs)))]


def rank(A, mod=None):
    A = [list(row) for row in A]
    if not A:
        return 0
    m, n = len(A), len(A[0])
    r = 0
    for j in range(n):
        pivot = next((i for i in range(r, m) if A[i][j]), None)
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        inv = (1 / A[r][j] if mod is None else pow(A[r][j], -1, mod))
        A[r] = [v * inv if mod is None else v * inv % mod for v in A[r]]
        for i in range(r + 1, m):
            u = A[i][j]
            if u:
                A[i] = [v - u*w if mod is None else (v-u*w) % mod
                        for v, w in zip(A[i], A[r])]
        r += 1
        if r == m:
            break
    return r


def solve(A, rhs):
    """Solve an invertible square system over Q, with exact arithmetic."""
    n = len(rhs)
    M = [[F(v) for v in row] + [F(b)] for row, b in zip(A, rhs)]
    assert len(M) == n and all(len(row) == n+1 for row in M)
    for j in range(n):
        pivot = next(i for i in range(j, n) if M[i][j])
        M[j], M[pivot] = M[pivot], M[j]
        p = M[j][j]
        M[j] = [v/p for v in M[j]]
        for i in range(n):
            if i != j:
                u = M[i][j]
                if u:
                    M[i] = [a-u*b for a, b in zip(M[i], M[j])]
    return [row[-1] for row in M]


def c2(a):
    return a*(a-1)//2  # valid also for negative a


def initial_W(fs, rs):
    W = {(0, 0): -sum(r*r for r in rs)}
    for f, r in zip(fs, rs):
        W[(f, -f)] = W[(-f, f)] = r*r/2
    return W


def base_jets(W, n):
    return tuple(sum(w * F(2)**((a+b)*n) * coeff
                     for (a,b), w in W.items()
                     for coeff in [(1, b*n, c2(b*n))[j]]) for j in range(3))


def row(n, labs, mod=None):
    if mod is None:
        return [F(n)**j * F(2)**(q*n) for q,j in labs]
    return [pow(n, j, mod)*pow(2, q*n, mod) % mod for q,j in labs]


def check_exact(fs, make_indices):
    G = groups(fs); labs = labels(G); L = len(labs)
    ns = make_indices(L+1)
    assert len(ns) == L+1 and len(set(ns)) == L+1
    M = [row(n, labs) for n in ns]
    assert rank(M) == L
    assert rank([r+[F(n*n)] for r,n in zip(M, ns)]) == L+1
    rs = [F(j+2, j+1) for j in range(len(fs))]
    W = initial_W(fs, rs)
    kap = sum(r*r*f*f for f,r in zip(fs,rs))/2
    for n in ns:
        assert base_jets(W,n) == (0,0,kap*n*n)
    # Solve the leading correction using all L confluent columns, on L rows.
    # The correction is in epsilon times the original columns and cancels G
    # modulo epsilon^3; higher terms are solved over the local ring in the proof.
    ns0 = ns[:-1]
    h = solve(M[:-1], [-kap*n*n for n in ns0])
    # Independently translate the jet correction into original column jets.
    delta1, delta2 = defaultdict(F), defaultdict(F)
    for (q,j), val in zip(labs,h):
        a,b = G[q][0]
        if j == 0:
            delta2[(a,b)] += val
        else:
            a1,b1 = G[q][1]
            delta1[(a1,b1)] += val/(b1-b)
            delta1[(a,b)] -= val/(b1-b)
    for n in ns0:
        g0,g1,g2 = base_jets(W,n)
        for (a,b),v in delta1.items():
            g1 += v*F(2)**((a+b)*n)
            g2 += v*b*n*F(2)**((a+b)*n)
        for (a,b),v in delta2.items():
            g2 += v*F(2)**((a+b)*n)
        assert (g0,g1,g2) == (0,0,0)
    print(f'Q exact: f={fs}; sample={make_indices.__name__}; L={L}; rank={L}/{L+1} after adding n^2; '
          'baseline and positive correction jets verified')


def check_mod(fs, make_indices, p=1_000_000_007):
    G=groups(fs); labs=labels(G); L=len(labs)
    ns=make_indices(L+1)
    assert len(ns)==L+1 and len(set(ns))==L+1
    M=[row(n,labs,p) for n in ns]
    # A full-rank reduction mod p certifies the rational rank at x=2:
    # all denominators are powers of 2, which are invertible mod p.
    assert rank(M,p)==L
    assert rank([r+[n*n%p] for r,n in zip(M,ns)],p)==L+1
    print(f'F_{p} exact: f={fs}; sample={make_indices.__name__}; L={L}; ranks {L}, {L+1}')


def consecutive(n):
    return list(range(n))


def irregular(n):
    return [(-1)**j*(j+1) for j in range(n)]


def main():
    for k in range(1,11):
        assert len(labels(groups(list(range(1,k+1))))) == 8*k
        assert len(labels(groups([5**j for j in range(k)]))) == 4*k*k+2*k+2
    print('Consecutive and base-five extremal sumset formulas verified for k=1..10.')
    for fs in ([1],[2],[1,2],[1,5],[2,3]):
        for indices in (consecutive, irregular):
            check_exact(fs,indices)
    for fs in ([1,2,3],[1,5,25],[2,5,9],[1,2,3,4],[1,5,25,125]):
        for indices in (consecutive, irregular):
            check_mod(fs,indices)
    print('All finite checks passed. General claims depend on the written proof.')


if __name__ == '__main__':
    main()
