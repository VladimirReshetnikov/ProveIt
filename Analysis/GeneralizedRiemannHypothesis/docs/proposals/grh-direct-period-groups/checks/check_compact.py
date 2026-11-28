"""Exact checks for both compact lifts, with indefinite, non-Euclidean frame changes."""
from sympy import I, Matrix, Rational, diag, eye, zeros


def check_equal(a, b):
    if (a - b).applyfunc(lambda z: z.expand()) != zeros(*a.shape):
        raise ValueError("matrix identity failed")


def main():
    tests = 0
    for t in (Rational(1, 4), Rational(-1, 3), Rational(2, 3)):
        # Rational hyperbolic rotation A*J A=J, mixing the common positive line with a negative line.
        c, s = (1 + t*t) / (1 - t*t), 2*t / (1 - t*t)
        A = Matrix([[c, 0, s], [0, 1, 0], [s, 0, c]])
        J = diag(1, 1, -1)
        Q = eye(3)[:, :1]
        B = eye(3)[:, :2]
        Q2 = eye(2)[:, :1]
        # In physical coordinates the definite plane D is the first two coordinate axes.
        # Choose an isometry C taking A Q to Q, and using signed-adjoint row transport.
        C = A.inv()
        D = B
        i0 = A * D
        Q1 = A * Q
        check_equal(C.H * J * C, J)
        check_equal(C*i0, D)
        check_equal(i0*Q2, Q1)
        check_equal((D*Q2).H * C, Q1.H * J)
        for phase in (I, -1, (3+4*I)/5):
            u = Matrix([[phase]])
            h = eye(2) + Q2*(u-eye(1))*Q2.H
            embed = eye(3) + D*(h-eye(2))*D.H
            check_equal(C.inv()*embed*C-eye(3), Q1*(u-eye(1))*Q1.H*J)
            # A second change of coordinates puts the common columns on actual positive
            # coordinate axes as in the repository, while keeping C non-Euclidean.
            signed = diag(1, 1, -1)
            w = Matrix([[1,0,0], [0,c,s], [0,s,c]])
            C = w.inv()
            Q1 = Q
            check_equal(C.inv()*embed*C-eye(3), Q1*(u-eye(1))*Q1.H)
            # Put the extra negative coordinate in the smaller space and the added
            # positive line last for the restriction map, as in PositionGroup.
            Jr = diag(1,-1,1)
            wr = Matrix([[1,0,0], [0,c,s], [0,s,c]])
            check_equal(wr.H*Jr*wr, Jr)
            g = diag(phase,1)
            check_equal(wr*diag(g,1)*wr.inv()-eye(3), Q*(u-eye(1))*Q.H)
            # Restart the next phase with the non-coordinate model as well.
            C, Q1 = A.inv(), A*Q
            tests += 1
    print(f"Passed {tests} exact compact-lift cases for both period domains.")


if __name__ == "__main__":
    main()
