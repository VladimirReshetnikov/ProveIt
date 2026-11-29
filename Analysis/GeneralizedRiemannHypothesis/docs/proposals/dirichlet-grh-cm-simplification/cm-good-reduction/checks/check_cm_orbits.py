"""Actual CM ideal cycles, exact lattice arithmetic and high-precision half-period values.

Requires Python 3, SymPy and mpmath. Lattice bases are columns in (1, omega).
No transition polynomial or class polynomial is used to generate the samples.
"""
from math import isqrt, lcm

import mpmath as mp
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def bits(vector):
    assert all(x.q == 1 for x in vector)
    return tuple(int(x) % 2 for x in vector)


def labels(basis, omega):
    action = basis.inv() * omega * basis
    assert all(x.q == 1 for x in action)
    classes = [(1, 0), (0, 1), (1, 1)]
    triples = []
    for t in classes:
        p = bits(action * Matrix(t))
        bar = bits((eye(2) - action) * Matrix(t))
        if p in classes and bar in classes:
            triples.append((t, p, bar))
    assert len(triples) == 1
    return triples[0]


def enlarge(basis, p):
    generators = basis.row_join(basis * Matrix(p) / 2)
    denom = lcm(*(int(x.q) for x in generators))
    new = hermite_normal_form((denom * generators).applyfunc(int)) / denom
    assert new.det() == basis.det() / 2
    return new


def closing_multiplier(basis, omega, d, n):
    # Since 1 belongs to every enlarged lattice, alpha*L_n=L_0 implies alpha in L_0.
    # Its norm is 2^n. Enumerate all integer solutions of (2a+b)^2+d b^2=4*2^n.
    bound = 4 * 2**n
    for b in range(-isqrt(bound // d), isqrt(bound // d) + 1):
        square = bound - d * b * b
        root = isqrt(square)
        if root * root != square:
            continue
        for s in sorted({root, -root}):
            if (s - b) % 2 == 0:
                a = (s - b) // 2
                change = (a * eye(2) + b * omega) * basis
                if all(x.q == 1 for x in change) and change.det() == 1:
                    return (a, b), change
    return None


def cross_ratio(basis, distinguished, prime, complementary, omega_complex):
    def embed(x):
        return mp.mpf(int(x.p)) / int(x.q)
    a, b = [embed(basis[0, j]) + omega_complex * embed(basis[1, j]) for j in range(2)]
    tau = b / a
    assert mp.im(tau) > 0
    q = mp.exp(mp.pi * mp.j * tau)
    th2, th3, th4 = [mp.jtheta(i, 0, q)**4 for i in (2, 3, 4)]
    # The same common factor pi^2/(3a^2) cancels from the two differences.
    wp = {(1, 0): th3 + th4, (0, 1): -th3 - th2, (1, 1): th2 - th4}
    return (wp[prime] - wp[distinguished]) / (wp[complementary] - wp[distinguished])


def check(d, expected_period):
    mp.mp.dps = 110
    omega_complex = (1 + mp.j * mp.sqrt(d)) / 2
    omega = Matrix([[0, -(1 + d) // 4], [1, 1]])
    lattice = eye(2)
    values = []
    label_rows = []
    for n in range(expected_period + 1):
        t, p, bar = labels(lattice, omega)
        w = cross_ratio(lattice, t, p, bar, omega_complex)
        assert min(abs(w), abs(1-w)) > mp.mpf('1e-90')
        values.append(w)
        label_rows.append((t, p, bar))
        print(f"  n={n}  basis={lattice.tolist()}  (t,P,Pbar)={t,p,bar}")
        print(f"       w={mp.nstr(w, 60)}")
        closes = closing_multiplier(lattice, omega, d, n)
        assert (closes is not None) == (n in (0, expected_period))
        if n == expected_period:
            print(f"  exact closing multiplier (a,b) for a+b*omega={closes[0]}")
            assert [bits(closes[1] * Matrix(x)) for x in (t, p, bar)] == list(label_rows[0])
            break
        new_lattice = enlarge(lattice, p)
        _, _, new_bar = labels(new_lattice, omega)
        transport = new_lattice.inv() * lattice
        assert bits(transport * Matrix(p)) == (0, 0)
        assert bits(transport * Matrix(bar)) == new_bar
        lattice = new_lattice
    residuals = [abs(v*v - 16*w*(w-1)*(1-v)) for w, v in zip(values, values[1:])]
    discriminants = [16*(w-1)**2/w for w in values[:-1]]
    delta_error = abs(mp.fprod(discriminants) - (-1)**expected_period)
    closure_error = abs(values[-1] - values[0])
    assert max(*residuals, delta_error, closure_error) < mp.mpf('1e-90')
    print(f"  maximum absolute edge residual={mp.nstr(max(residuals), 5)}")
    print(f"  absolute closure error={mp.nstr(closure_error, 5)}")
    print(f"  absolute error in product Delta=(-1)^{expected_period}: {mp.nstr(delta_error, 5)}")


if __name__ == '__main__':
    for d, period in [(7, 1), (23, 3), (31, 3)]:
        print(f"d={d}, expected least period {period}")
        check(d, period)
