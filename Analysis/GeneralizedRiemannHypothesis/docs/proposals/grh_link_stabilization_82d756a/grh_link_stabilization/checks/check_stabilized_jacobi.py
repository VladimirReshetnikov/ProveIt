#!/usr/bin/env python3
"""Exact regression checks for quotient-free stabilization (not a Lean check).

Requires Python 3 and SymPy. All calculations use integers or Gaussian integers.
The proof is the displayed block inverse and triangular coefficient shear;
these finite checks detect signs, omitted H terms, and index normalization.
"""
import itertools
import json
import math
import random
import sympy as sp


def rand_matrix(rng, n, m, gaussian=False):
    return sp.Matrix(n, m, lambda i, j: rng.randrange(-2, 3) +
                     (sp.I * rng.randrange(-1, 2) if gaussian else 0))


def simp(M):
    return M.applyfunc(sp.expand)


def eq(A, B):
    return simp(A - B) == sp.zeros(*A.shape)


def shear_basis(rng, n, gaussian=False):
    S = sp.eye(n)
    if n >= 2:
        for _ in range(2 * n):
            i, j = rng.sample(range(n), 2)
            S[i, :] = S[i, :] + (rng.choice([-1, 1]) +
                (sp.I if gaussian else 0)) * S[j, :]
    return S


def sat_index(M):
    """Index of Z-column lattice in its saturation, for independent columns."""
    n, k = M.shape
    assert M.rank() == k
    g = 0
    for rows in itertools.combinations(range(n), k):
        d = int(M.extract(rows, range(k)).det())
        g = math.gcd(g, abs(d))
    return g


def one_case(rng, r, cdim, fdim, pwidth, gaussian=False):
    n = 2 * r + cdim
    Zrr, Zrc = sp.zeros(r), sp.zeros(r, cdim)
    # Allow odd diagonal entries. Symmetrizing by A+A* alone would miss them.
    H0 = rand_matrix(rng, r, r, gaussian)
    for i in range(r):
        H0[i, i] = rng.randrange(-2, 3)
        for j in range(i):
            H0[i, j] = sp.conjugate(H0[j, i])
    K = sp.diag(*[rng.choice([-1, 1]) for _ in range(cdim)])
    J0 = sp.BlockMatrix([[Zrr, sp.eye(r), Zrc],
                         [sp.eye(r), H0, Zrc],
                         [Zrc.T, Zrc.T, K]]).as_explicit()
    S = shear_basis(rng, n, gaussian)
    Sinv = simp(S.inv())
    J = simp(S.conjugate().T * J0 * S)
    U0 = sp.eye(n)[:, :r]
    U = simp(Sinv * U0)
    R0 = sp.eye(r).row_join(rand_matrix(rng, r, r + cdim, gaussian))
    R = simp(R0 * S)
    D = simp(J.inv() * R.conjugate().T)
    H = simp(D.conjugate().T * J * D)
    E = simp(sp.eye(n) - U * R)
    L = U.row_join(D)
    G = simp(L.conjugate().T * J * L)
    Ginv = sp.BlockMatrix([[-H, sp.eye(r)],
                          [sp.eye(r), sp.zeros(r)]]).as_explicit()
    P = simp(sp.eye(n) - U * D.conjugate().T * J - D * U.conjugate().T * J +
             U * H * U.conjugate().T * J)
    assert eq(R * U, sp.eye(r))
    assert eq(D.conjugate().T * J, R)
    assert eq(E * E, E)
    assert eq(E * U, sp.zeros(n, r))
    assert eq(R * E, sp.zeros(r, n))
    assert eq(U.conjugate().T * J * U, sp.zeros(r))
    assert eq(G * Ginv, sp.eye(2 * r))
    assert eq(P * P, P)
    assert eq(P.conjugate().T * J, J * P)
    assert eq(P * L, sp.zeros(n, 2 * r))
    assert eq(L.conjugate().T * J * P, sp.zeros(2 * r, n))
    assert sp.expand(G.det()) == (-1) ** r
    # The complement columns are deliberately nonsaturated in integer cases.
    X = sp.zeros(cdim, fdim)
    for i in range(fdim):
        X[i, i] = rng.choice([2, 3, 5])
    A = rand_matrix(rng, r, fdim, gaussian)
    F = simp(Sinv * A.col_join(sp.zeros(r, fdim)).col_join(X))
    p0 = rand_matrix(rng, r, pwidth, gaussian).col_join(sp.zeros(r, pwidth)).col_join(
        rand_matrix(rng, cdim, pwidth, gaussian))
    p = simp(Sinv * p0)
    Z = F.row_join(p)
    assert eq(U.conjugate().T * J * Z, sp.zeros(r, fdim + pwidth))
    assert eq(P * Z, Z - U * D.conjugate().T * J * Z)
    assert eq(P * Z, E * Z)
    assert eq(L.conjugate().T * J * E * Z, sp.zeros(2*r, fdim+pwidth))
    assert eq((E * Z).conjugate().T * J * (E * Z), Z.conjugate().T * J * Z)
    assert eq((P * Z).conjugate().T * J * (P * Z), Z.conjugate().T * J * Z)
    border = sp.zeros(fdim + pwidth)
    for i in range(fdim, fdim + pwidth):
        border[i, i] = 3
    bigborder = sp.zeros(2 * r).row_join(sp.zeros(2 * r, fdim + pwidth)).col_join(
        sp.zeros(fdim + pwidth, 2 * r).row_join(border))
    big = L.row_join(Z)
    # Expand Gaussian entries before exact domain elimination. Unevaluated
    # expression-domain pivot tests are inappropriate for this regression.
    Mbig = simp(big.conjugate().T * J * big + bigborder)
    Msmall = simp(Z.conjugate().T * J * Z + border)
    detbig = sp.expand(Mbig.det(method="domain-ge"))
    detsmall = sp.expand(Msmall.det(method="domain-ge"))
    assert sp.simplify(detbig - (-1) ** r * detsmall) == 0
    # The unit integral coefficient shear removes U-components from F.
    alpha = simp(D.conjugate().T * J * F)
    T = sp.eye(2 * r + fdim)
    T[:r, 2 * r:] = -alpha
    Fwide = L.row_join(F)
    assert eq(Fwide * T, L.row_join(simp(P * F)))
    assert T.det() == 1
    if not gaussian:
        assert sat_index(Fwide) == sat_index(simp(P * F))
        # M contains U. Its torsion index is preserved under E.
        assert sat_index(U.row_join(F)) == sat_index(simp(E * F))
    return {"rank_isotropic": r, "rank_complement": cdim,
            "rank_F": fdim, "border_width": pwidth, "gaussian": gaussian}


def worked_example():
    J = sp.Matrix([[0, 1, 0, 0], [1, 1, 0, 0],
                   [0, 0, 1, 0], [0, 0, 0, 1]])
    U = sp.Matrix([1, 0, 0, 0])
    R = U.T
    D = J.inv() * R.T
    E = sp.eye(4) - U * R
    F = sp.Matrix([1, 0, 2, 0])
    p = sp.Matrix([[2, -1], [0, 0], [0, 1], [3, 0]])
    n = sp.Matrix([0, 0, 0, 1])
    c = 5
    small = F.row_join(p)
    wide = U.row_join(D).row_join(F)
    big = wide.row_join(p)
    B = small.T * J * small + sp.diag(0, c, c)
    Bwide = big.T * J * big + sp.diag(0, 0, 0, c, c)
    form = (n.T * (J + sp.Rational(1, c)*J*p*p.T*J) * n)[0]
    idx = sat_index(wide)
    assert B == sp.Matrix([[4, 0, 2], [0, 14, 0], [2, 0, 6]])
    assert B.det() == 280 and Bwide.det() == -280
    assert idx == 2 and form == sp.Rational(14, 5)
    assert form * idx**2 * c**2 == 280
    assert (D.T * J * D)[0] == -1
    assert E * D != sp.zeros(4, 1)  # E is not the global orthogonal projector.
    return {"small_bordered_determinant": 280,
            "stabilized_bordered_determinant": -280,
            "coefficient_saturation_index": idx,
            "complement_form": str(form), "border_scalar": c,
            "border_width": 2, "dual_self_pairing": -1}


def small_modular_checks():
    # Exhaust all parameters in a small universal rank-one family modulo
    # 2, 3, 4, 5 and 8. This includes nonfields and characteristic two.
    count = 0
    for modulus in [2, 3, 4, 5, 8]:
        def zero_mod(M):
            return all(int(z) % modulus == 0 for z in M)
        U = sp.Matrix([1, 0, 0])
        for h, a, b in itertools.product(range(modulus), repeat=3):
            J = sp.Matrix([[0, 1, 0], [1, h, 0], [0, 0, 1]])
            R = sp.Matrix([[1, a, b]])
            D = J.inv() * R.T
            E = sp.eye(3) - U * R
            Z = sp.Matrix([[a, b], [0, 0], [b, 1]])
            H = (D.T * J * D)[0]
            G = sp.Matrix([[0, 1], [1, H]])
            Ginv = sp.Matrix([[-H, 1], [1, 0]])
            assert zero_mod(G * Ginv - sp.eye(2))
            assert zero_mod(E * E - E)
            assert zero_mod(U.row_join(D).T * J * E * Z)
            assert zero_mod((E * Z).T * J * (E * Z) - Z.T * J * Z)
            big = U.row_join(D).row_join(Z)
            Bwide = big.T * J * big + sp.diag(0, 0, 0, 1)
            B = Z.T * J * Z + sp.diag(0, 1)
            assert int(Bwide.det() + B.det()) % modulus == 0
            count += 1
    return count


def main():
    rng = random.Random(20261128)
    cases = []
    for gaussian in [False, True]:
        for r, cdim, fdim, pwidth in [(0, 2, 1, 2), (1, 1, 0, 1), (1, 2, 1, 2),
                                    (1, 3, 2, 2), (2, 1, 1, 1), (2, 2, 1, 2),
                                    (2, 3, 2, 1), (3, 1, 1, 1)]:
            for _ in range(2):
                cases.append(one_case(rng, r, cdim, fdim, pwidth, gaussian))
    # Negative control: omitting U H U* J breaks projection when H != 0.
    J = sp.Matrix([[0, 1], [1, 0]])
    U, D = sp.Matrix([1, 0]), sp.Matrix([1, 1])
    bad = sp.eye(2) - U * D.T * J - D * U.T * J
    assert bad * bad != bad
    # Negative control: Gram preservation requires the U-perpendicular hypothesis.
    J = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    E0 = sp.diag(0, 1, 1)
    t = sp.Matrix([1, 1, 1])
    assert (E0 * t).T * J * (E0 * t) != t.T * J * t
    # A border outside U-perp also destroys the stabilization determinant.
    U = sp.Matrix([1, 0])
    J = sp.Matrix([[0, 1], [1, 0]])
    D = sp.Matrix([0, 1])
    p = sp.Matrix([1, 1])
    big = U.row_join(D).row_join(p)
    assert (big.T * J * big + sp.diag(0, 0, 1)).det() != -(p.T * J * p + sp.eye(1)).det()
    # Nonsaturated U has only a nonintegral dual in this example.
    Ubad = sp.Matrix([2, 0])
    Rbad = sp.Matrix([[sp.Rational(1, 2), 0]])
    Dbad = J.inv() * Rbad.T
    assert Rbad * Ubad == sp.eye(1)
    assert any(z.q != 1 for z in Dbad)
    example = worked_example()
    modular_cases = small_modular_checks()
    print(json.dumps({"status": "passed", "exact_cases": len(cases),
                      "saturation_index_cases": sum(not c["gaussian"] for c in cases),
                      "torsion_index_cases": sum(not c["gaussian"] for c in cases),
                      "modular_cases": modular_cases,
                      "negative_controls": 4, "seed": 20261128,
                      "scope": "finite algebra regression; no Lean build",
                      "sympy_version": sp.__version__, "worked_example": example,
                      "cases": cases}, indent=2))


if __name__ == "__main__":
    main()
