"""Exact toy checks for the bordered Selmer determinant. Requires SymPy."""
from itertools import product

from sympy import Matrix, Poly, diag, eye, expand, symbols, zeros


def stack(blocks):
    return Matrix.vstack(*blocks)


def border(F, H, V, D):
    return stack([F.row_join(H), V.row_join(-D)])


def kernel_member(A, z, modulus):
    return all(int(a) % modulus == 0 for a in A * z)


def check():
    # Two local blocks on four cochain coordinates, with slopes 2 and 0.
    # The first Frobenius matrix is the identity modulo 4 and differs over Z.
    # The second Frobenius matrix need not reduce to the identity.
    Y, X1, X2 = symbols("Y X1 X2")
    xs = (X1, X2)
    slopes = (2, 0)
    As = (Matrix([[1, 4], [0, 1]]), Matrix([[0, -1], [1, 0]]))
    gamma = (eye(4)[0:2, :], eye(4)[2:4, :])
    phi = (eye(4)[2:4, :], eye(4)[0:2, :])
    Ms = [(1 + Y) * A - eye(2) for A in As]
    ties = [g - s * f for g, s, f in zip(gamma, slopes, phi)]
    raw = [M * g - x * f for M, x, g, f in zip(Ms, xs, gamma, phi)]
    corrected = [M * T + (s * Y - x) * f
                 for M, T, s, x, f in zip(Ms, ties, slopes, xs, phi)]
    for U, R in zip(corrected, raw):
        for c in U - R:
            assert all(int(a) % 4 == 0 for a in Poly(c, Y, X1, X2).coeffs())

    # A tagged sharp-minor pattern with two ordinary and two selected tie rows.
    F = Matrix([[1, Y, X2, 0], [0, 0, 0, 0],
                [0, 1, Y, 1], [0, 0, 0, 0]])
    H = zeros(4)
    H[1, 0] = 1
    H[3, 3] = 1
    T, V, D = stack(ties), stack(corrected), diag(*Ms)
    C = border(F, H, V, D)
    line = {X1: 2 * Y, X2: 0}
    assert (V.subs(line) - D * T).applyfunc(expand) == zeros(4)
    Gdet = (F.subs(line) + H * T).det()
    assert abs(Gdet.subs(Y, 0)) == 2
    assert D.subs(Y, 0).det() == 0  # singular Frobenius factor at zero
    det_at_line = Gdet * (-D).det()
    assert expand(C.subs(line).det() - det_at_line) == 0

    # The local formulas need true torsion only at the kernel embedding.
    # +/-1 are genuine roots of 2-power order. The shift is 0 or -2.
    # Exhaust all cochains modulo 4, including singular specializations.
    witnesses = 0
    for y, x1, x2 in product([0, -2], repeat=3):
        ev = {Y: y, X1: x1, X2: x2}
        equations = stack([F, *raw]).subs(ev)
        C0 = C.subs(ev)
        count = 0
        for zz in product(range(4), repeat=4):
            z = Matrix(zz)
            if kernel_member(equations, z, 4):
                assert kernel_member(C0, z.col_join(zeros(4, 1)), 4)
                count += 1
        determinant = int(C0.det())
        assert determinant % count == 0
        witnesses += count
    print("Verified the polynomial block identity, both modulo-4 correction blocks,")
    print(f"and {witnesses} kernel embeddings at 8 genuine torsion tuples.")


if __name__ == "__main__":
    check()
