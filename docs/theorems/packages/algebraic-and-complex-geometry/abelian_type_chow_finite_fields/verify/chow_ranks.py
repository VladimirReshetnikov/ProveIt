#!/usr/bin/env python3
"""
Ranks of the Chow groups CH^n(A) of abelian varieties over finite fields.

By Theorems A and E of the paper (which rest on the imported Tate
conjecture for abelian varieties over finite fields),

    rho_n(A) := rank CH^n(A) = #{ S subset {1..2g} : |S| = 2n, prod_{i in S} pi_i = q^n },

where pi_1..pi_2g are the eigenvalues of the q-Frobenius on H^1.  This script

  1. computes Weil polynomials of sample curves by exact point counting,
  2. computes rho_n EXACTLY as the nullity of  Lambda^{2n}(M) - q^n  over Z,
     where M is a semisimple integer matrix with the given characteristic
     polynomial (block companion matrices of the irreducible factors),
  3. recomputes rho_n numerically from the roots (independent check),
  4. computes lambda_n, the dimension of the span of n-fold products of
     divisor classes, twice: exactly (Q-span of n-fold wedge products of
     ker(Lambda^2 M - q)) and numerically (subsets that are disjoint unions of
     pairs with product q); rho_n - lambda_n counts exotic classes,
  5. checks Poincare duality rho_n = rho_{g-n} and unimodality (consequences
     of Theorem D), and the classical value of rho_1 where known.

The computation proves nothing about the theorems; it evaluates the formula
and tests the consistency conditions the theorems predict.

Requires: python-flint, mpmath.
"""
import itertools
import sys
from math import comb

import flint
import mpmath as mp

mp.mp.dps = 80


# ---------------------------------------------------------------- point counts
def count_hyperelliptic(p, k, f):
    """#C(F_{p^k}) for the smooth projective model of y^2 = f(x), p odd, f squarefree."""
    ctx = flint.fq_default_ctx(p, k)
    q = p ** k
    deg = len(f) - 1
    half = (q - 1) // 2
    n = 0
    one = ctx.one()
    for coeffs in itertools.product(range(p), repeat=k):
        x = ctx(list(coeffs))
        v = ctx(0)
        for c in reversed(f):
            v = v * x + c
        if v.is_zero():
            n += 1
        elif (v ** half) == one:
            n += 2
    if deg % 2 == 1:
        n += 1
    else:
        lead = ctx(f[-1])
        if (lead ** half) == one:
            n += 2
    return n


def weil_poly_from_counts(q, g, counts):
    """Characteristic polynomial of Frobenius on H^1 (degree 2g, as coefficient
    list low->high) from N_1..N_g."""
    a = [q ** k + 1 - counts[k - 1] for k in range(1, g + 1)]  # power sums p_k
    e = [flint.fmpq(1)]
    for j in range(1, g + 1):
        s = flint.fmpq(0)
        for i in range(1, j + 1):
            s += (-1) ** (i - 1) * e[j - i] * a[i - 1]
        e.append(s / j)
    assert all(x.q == 1 for x in e), "non-integral symmetric function: bad point count"
    e = [int(x.p) for x in e]
    for j in range(g + 1, 2 * g + 1):
        e.append(q ** (j - g) * e[2 * g - j])
    # P(T) = sum_j (-1)^j e_j T^{2g-j}
    coeffs = [0] * (2 * g + 1)
    for j in range(2 * g + 1):
        coeffs[2 * g - j] = (-1) ** j * e[j]
    return coeffs


def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def poly_pow(a, n):
    r = [1]
    for _ in range(n):
        r = poly_mul(r, a)
    return r


# ---------------------------------------------------------------- exact ranks
def semisimple_matrix(coeffs):
    """Integer matrix, diagonalizable over C, with characteristic polynomial P."""
    P = flint.fmpz_poly(coeffs)
    c, fac = P.factor()
    assert c == 1
    blocks = []
    for f, m in fac:
        fl = [int(x) for x in f.coeffs()]
        d = len(fl) - 1
        assert fl[-1] == 1
        C = [[0] * d for _ in range(d)]
        for i in range(1, d):
            C[i][i - 1] = 1
        for i in range(d):
            C[i][d - 1] = -fl[i]
        blocks += [C] * m
    N = sum(len(b) for b in blocks)
    M = [[0] * N for _ in range(N)]
    o = 0
    for b in blocks:
        d = len(b)
        for i in range(d):
            for j in range(d):
                M[o + i][o + j] = b[i][j]
        o += d
    return M


def compound(M, k):
    N = len(M)
    subs = list(itertools.combinations(range(N), k))
    rows = []
    for I in subs:
        sub_rows = [M[i] for i in I]
        row = []
        for J in subs:
            if k == 0:
                row.append(1)
                continue
            entries = [r[j] for r in sub_rows for j in J]
            if not any(entries):
                row.append(0)
                continue
            row.append(int(flint.fmpz_mat(k, k, entries).det()))
        rows.append(row)
    return rows


def exact_rank(coeffs, q, n):
    """nullity of Lambda^{2n}(M) - q^n, exactly."""
    M = semisimple_matrix(coeffs)
    L = compound(M, 2 * n)
    D = len(L)
    for i in range(D):
        L[i][i] -= q ** n
    A = flint.fmpz_mat(D, D, [x for r in L for x in r])
    return D - A.rank()


def exact_lefschetz_dims(coeffs, q):
    """dim of the Q-span of n-fold products of elements of ker(Lambda^2 M - q)
    inside Lambda^{2n} Q^{2g}, for n = 0..g, exactly."""
    M = semisimple_matrix(coeffs)
    N = len(M)
    g = N // 2
    pairs = list(itertools.combinations(range(N), 2))
    L = compound(M, 2)
    for i in range(len(L)):
        L[i][i] -= q
    X, nullity = flint.fmpz_mat(len(L), len(L), [x for r in L for x in r]).nullspace()
    T1 = []
    for c in range(nullity):
        v = {frozenset(pairs[i]): int(X[i, c]) for i in range(len(pairs)) if int(X[i, c]) != 0}
        T1.append(v)

    def sign_merge(A, B):
        # sign of the permutation sorting (sorted A) followed by (sorted B)
        a, b = sorted(A), sorted(B)
        inv = sum(1 for x in a for y in b if x > y)
        return -1 if inv % 2 else 1

    def wedge(u, v):
        out = {}
        for A, x in u.items():
            for B, y in v.items():
                if A & B:
                    continue
                S = A | B
                out[S] = out.get(S, 0) + sign_merge(A, B) * x * y
        return {S: c for S, c in out.items() if c != 0}

    def rank_and_basis(vecs, k):
        subs = [frozenset(S) for S in itertools.combinations(range(N), k)]
        idx = {S: i for i, S in enumerate(subs)}
        if not vecs:
            return 0, []
        A = flint.fmpz_mat(len(vecs), len(subs), [0] * (len(vecs) * len(subs)))
        for r, v in enumerate(vecs):
            for S, c in v.items():
                A[r, idx[S]] = c
        rk = A.rank()
        # greedy basis extraction
        basis, cur = [], 0
        for v in vecs:
            if cur == rk:
                break
            trial = basis + [v]
            B = flint.fmpz_mat(len(trial), len(subs), [0] * (len(trial) * len(subs)))
            for r, w in enumerate(trial):
                for S, c in w.items():
                    B[r, idx[S]] = c
            if B.rank() == len(trial):
                basis = trial
                cur += 1
        return rk, basis

    dims = [1]
    W = [{frozenset(): 1}]
    for n in range(1, g + 1):
        prods = [wedge(w, t) for w in W for t in T1]
        rk, W = rank_and_basis([v for v in prods if v], 2 * n)
        dims.append(rk)
    return dims


# ---------------------------------------------------------------- numerics
def roots(coeffs):
    """Roots with multiplicity, computed factor by factor (factors are squarefree)."""
    c, fac = flint.fmpz_poly(coeffs).factor()
    out = []
    for f, m in fac:
        fl = [int(x) for x in f.coeffs()]
        if len(fl) == 2:
            r = [mp.mpf(-fl[0]) / fl[1]]
        else:
            r = mp.polyroots([mp.mpf(x) for x in reversed(fl)], maxsteps=5000, extraprec=600)
        out += list(r) * m
    return out


def numeric_counts(coeffs, q, n):
    r = roots(coeffs)
    N = len(r)
    tol = mp.mpf(10) ** (-25)
    qpairs = set()
    for i, j in itertools.combinations(range(N), 2):
        if abs(r[i] * r[j] - q) < tol * q:
            qpairs.add((i, j))
    total = 0
    lef = 0
    for S in itertools.combinations(range(N), 2 * n):
        pr = mp.mpf(1)
        for i in S:
            pr *= r[i]
        if abs(pr - mp.mpf(q) ** n) < tol * mp.mpf(q) ** n:
            total += 1
            if has_pairing(S, qpairs):
                lef += 1
    return total, lef


def has_pairing(S, qpairs):
    if not S:
        return True
    a = S[0]
    for b in S[1:]:
        if (a, b) in qpairs:
            rest = tuple(x for x in S if x != a and x != b)
            if has_pairing(rest, qpairs):
                return True
    return False


# ---------------------------------------------------------------- driver
def fmt_poly(coeffs):
    terms = []
    for i in range(len(coeffs) - 1, -1, -1):
        c = coeffs[i]
        if c == 0:
            continue
        mon = "" if i == 0 else ("T" if i == 1 else f"T^{i}")
        if mon == "":
            terms.append(f"{c:+d}")
        elif abs(c) == 1:
            terms.append(("+" if c > 0 else "-") + mon)
        else:
            terms.append(f"{c:+d}{mon}")
    s = " ".join(terms)
    return s[1:] if s.startswith("+") else s


def analyse(name, q, coeffs, expected=None, expected_rho1=None):
    g = (len(coeffs) - 1) // 2
    print(f"\n== {name}")
    print(f"   q = {q}, g = {g}, P_1(T) = {fmt_poly(coeffs)}")
    c, fac = flint.fmpz_poly(coeffs).factor()
    print("   irreducible factors (degree^multiplicity):",
          " ".join(f"{len(f.coeffs()) - 1}^{m}" for f, m in fac))
    rho, lam = [], []
    for n in range(g + 1):
        ex = exact_rank(coeffs, q, n)
        num, lf = numeric_counts(coeffs, q, n)
        assert ex == num, (name, n, ex, num)
        rho.append(ex)
        lam.append(lf)
    lam_exact = exact_lefschetz_dims(coeffs, q)
    assert lam_exact == lam, (lam_exact, lam)
    print("   rho_n    (rank CH^n, exact) :", rho, "  sum =", sum(rho))
    print("   lambda_n (divisor-generated, exact):", lam)
    print("   exotic   (rho_n - lambda_n) :", [a - b for a, b in zip(rho, lam)])
    assert rho[0] == 1 and rho[g] == 1
    assert all(rho[n] == rho[g - n] for n in range(g + 1)), "Poincare duality fails"
    assert all(rho[n] <= rho[n + 1] for n in range(g // 2)), "unimodality fails"
    assert lam[1] == rho[1], "Tate's theorem for divisors"
    assert all(rho[n] <= comb(2 * g, 2 * n) for n in range(g + 1))
    if expected is not None:
        assert rho == expected, (rho, expected)
        print("   matches closed formula      :", expected)
    if expected_rho1 is not None:
        assert rho[1] == expected_rho1
    # signature of the intersection form on CH^{g/2} predicted by Theorem D
    if g % 2 == 0:
        m = g // 2
        prim = [rho[0]] + [rho[r] - rho[r - 1] for r in range(1, m + 1)]
        pos = sum(prim[r] for r in range(m + 1) if (r - m) % 2 == 0)
        neg = sum(prim[r] for r in range(m + 1) if (r - m) % 2 == 1)
        if m % 2 == 1:
            pos, neg = neg, pos
        print(f"   predicted signature of the intersection form on CH^{m}: (+{pos}, -{neg})")
    return rho


def curve(name, p, f, g):
    fp = flint.nmod_poly(f, p)
    assert fp.gcd(fp.derivative()).degree() == 0, f"{name}: f is not squarefree mod {p}"
    assert len(f) - 1 in (2 * g + 1, 2 * g + 2)
    counts = [count_hyperelliptic(p, k, f) for k in range(1, g + 1)]
    P = weil_poly_from_counts(p, g, counts)
    print(f"\n-- curve {name} over F_{p}: genus {g}, #C(F_p^k), k=1..{g}: {counts}")
    # sanity: Weil bound and functional equation are built in; check N_{g+1} prediction
    r = roots(P)
    pred = p ** (g + 1) + 1 - sum(z ** (g + 1) for z in r)
    actual = count_hyperelliptic(p, g + 1, f) if p ** (g + 1) <= 3000000 else None
    if actual is not None:
        assert abs(pred - actual) < mp.mpf(10) ** (-20), (pred, actual)
        print(f"   check: #C(F_p^{g+1}) = {actual} agrees with the value predicted by P_1")
    assert all(abs(abs(z) - mp.sqrt(p)) < mp.mpf(10) ** (-30) for z in r), "Riemann hypothesis"
    return P


def main():
    print("Chow ranks of abelian varieties over finite fields (formula of Theorem E)")

    # (a) ordinary elliptic curve and its powers: rho_n(E^g) = C(g,n)^2
    PE = curve("E: y^2 = x^3 + x + 1", 5, [1, 1, 0, 1], 1)
    assert PE[1] % 5 != 0
    for g in range(1, 5):
        analyse(f"E^{g}, E: y^2=x^3+x+1 over F_5 (ordinary)", 5, poly_pow(PE, g),
                expected=[comb(g, n) ** 2 for n in range(g + 1)])

    # (b) supersingular with Frobenius = -p over F_{p^2}: rho_n = C(2g,2n)
    for g in range(1, 5):
        analyse(f"E^{g}, E supersingular over F_9 with Frobenius -3", 9, poly_pow([3, 1], 2 * g),
                expected=[comb(2 * g, 2 * n) for n in range(g + 1)])

    # (c) products of pairwise non-isogenous ordinary elliptic curves over F_7
    Es = []
    seen = set()
    for a, b in [(1, 1), (1, 3), (2, 1), (3, 2), (1, 0), (0, 1), (1, 6), (2, 6)]:
        if (4 * a ** 3 + 27 * b ** 2) % 7 == 0:
            continue
        P = curve(f"y^2 = x^3 + {a}*x + {b}", 7, [b, a, 0, 1], 1)
        t = -P[1]
        if t % 7 != 0 and abs(t) not in seen:
            seen.add(abs(t))
            Es.append(P)
    Es = Es[:4]
    assert len(Es) == 4
    prod = [1]
    for i, P in enumerate(Es, 1):
        prod = poly_mul(prod, P)
        analyse(f"E_1 x ... x E_{i}, pairwise non-isogenous ordinary over F_7", 7, prod,
                expected=[comb(i, n) for n in range(i + 1)])

    # (d) Jacobians
    P2 = curve("C2: y^2 = x^5 + x + 2", 7, [2, 1, 0, 0, 0, 1], 2)
    analyse("Jac(C2), C2: y^2 = x^5+x+2 over F_7", 7, P2)
    P3 = curve("C3: y^2 = x^7 + x + 1", 5, [1, 1, 0, 0, 0, 0, 0, 1], 3)
    analyse("Jac(C3), C3: y^2 = x^7+x+1 over F_5", 5, P3)
    P4 = curve("C4: y^2 = x^9 + 2x + 1", 5, [1, 2, 0, 0, 0, 0, 0, 0, 0, 1], 4)
    analyse("Jac(C4), C4: y^2 = x^9+2x+1 over F_5 (a fourfold: codimension 2 is beyond Soule's range)", 5, P4)
    analyse("Jac(C2) x Jac(C2)  (fourfold)", 7, poly_mul(P2, P2))

    # (e) Fermat-type Jacobians with exotic Tate classes
    for p in (19, 37):
        P9 = curve("C9: y^2 = x^9 + 1", p, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1], 4)
        analyse(f"Jac(C9), C9: y^2 = x^9+1 over F_{p}", p, P9)

    print("\nAll consistency checks passed.")


if __name__ == "__main__":
    main()
