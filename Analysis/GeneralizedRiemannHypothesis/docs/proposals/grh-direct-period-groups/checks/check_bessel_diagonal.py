"""Exact Bessel diagonal witness with a hyperbolic pair and a non-unitary S.
Requires SymPy. All entries are integers or rational Gaussian numbers.
"""
from sympy import I, Matrix, Rational, diag, eye, zeros


def columns(indices, size):
    return eye(size)[:, indices]


def check():
    # Standard physical basis e, x_1, x_2, x_3, z, f. Pair e with f.
    J = diag(0, 1, 1, 1, -1, 0)
    J[0, 5] = J[5, 0] = 1
    D = columns([1, 2, 3], 6)
    # Two common coordinates are permuted on the small block.
    Q2 = columns([1, 0], 3)
    Q1 = columns([0, 1], 6)
    # In input coordinates the last four signs alternate +,-,+,-.
    ambient_form = diag(1, 1, 1, -1, 1, -1)
    e, x1, x2, x3, z, f = [eye(6)[:, i] for i in range(6)]
    sign_frame = Matrix.hstack(x2, x1, e + f/2, e - f/2, x3, z)
    assert sign_frame.H * J * sign_frame == ambient_form
    rotations = [
        eye(2),
        Matrix([[0, -1], [1, 0]]),
        Matrix([[0, I], [I, 0]]),
        Matrix([[Rational(3, 5), I*Rational(4, 5)],
                [I*Rational(4, 5), Rational(3, 5)]]),
    ]
    count = 0
    for t in (2, 3, 5):
        # A rational U(1,1) boost, acting on the non-common x_3,z plane.
        c, s = Rational(t*t+1, 2*t), Rational(t*t-1, 2*t)
        boost = eye(6)
        boost[3:5, 3:5] = Matrix([[c, s], [s, c]])
        S = boost * sign_frame
        assert S.H * J * S == ambient_form
        assert S.inv() != S.H
        inclusion = S.inv() * D
        E = D * Q2
        assert inclusion * Q2 == Q1
        assert S.inv() * E == Q1 and E.H * S == Q1.H
        # The row equality on all three definite basis vectors need not agree
        # with the adjoint of the transported three-column inclusion.
        assert D.H * S != inclusion.H
        for u in rotations:
            assert u.H*u == eye(2)
            h = eye(3)+Q2*(u-eye(2))*Q2.H
            g = eye(6)+D*(h-eye(3))*D.H
            assert g.H*J*g == J
            assert S.inv()*g*S-eye(6) == Q1*(u-eye(2))*Q1.H
            assert h-eye(3) == Q2*(u-eye(2))*Q2.H
            count += 1
    return count


if __name__ == '__main__':
    print(f'{check()} exact Bessel diagonal instances passed.')
