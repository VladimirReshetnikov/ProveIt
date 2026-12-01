#!/usr/bin/env python3
"""Small exact checks of the partially distinguishable photon reduction.

Python 3.9+; standard library only. The program counts using unnormalized
states and Gaussian integer matrices. For physical examples it checks
W* W = D^2 I, so W/D is exactly unitary. The optical probability for a
pure component is the computed numerator divided by D^(2n) ||psi||^2.
"""

from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import factorial, prod


@dataclass(frozen=True)
class Gaussian:
    re: int = 0
    im: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            other = Gaussian(other)
        return Gaussian(self.re + other.re, self.im + other.im)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = Gaussian(other)
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.im * other.re + self.re * other.im)

    __rmul__ = __mul__

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def conj(self):
        return Gaussian(self.re, -self.im)


ONE, ZERO = Gaussian(1), Gaussian()


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def matmul(a, b):
    return [[sum((x * y for x, y in zip(row, col)), ZERO)
             for col in zip(*b)] for row in a]


def adjoint(a):
    return [[v.conj() for v in col] for col in zip(*a)]


def randomish(n, salt):
    return [[Gaussian((5*i + 3*j + i*j + salt) % 7 - 3,
                      (2*i + 4*j + salt*j + i*i) % 5 - 2)
             for j in range(n)] for i in range(n)]


def unitary_numerator(m):
    # Each two-mode block [3,-conj(b); b,3] divided by 5 is unitary.
    w, denominator = eye(m), 1
    for i, j in combinations(range(m), 2):
        b = [Gaussian(4), Gaussian(0, 4), Gaussian(-4)][(i + j) % 3]
        gate = [[5*v for v in row] for row in eye(m)]
        gate[i][i] = gate[j][j] = Gaussian(3)
        gate[i][j], gate[j][i] = -b.conj(), b
        w, denominator = matmul(gate, w), 5 * denominator
    assert matmul(adjoint(w), w) == [[denominator**2 * v for v in row]
                                    for row in eye(m)]
    return w


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def character(state, p):
    # T_p places the photon from input i at output p(i).
    inv = inverse(p)
    return sum((state.get(tuple(word[i] for i in inv), ZERO).conj() * amp
                for word, amp in state.items()), ZERO)


def monomial(a, p):
    return prod((a[p[i]][i] for i in range(len(p))), start=ONE)


def optical_polynomial(state, x, y):
    n = len(x)
    perms = list(permutations(range(n)))
    chars = {p: character(state, p) for p in perms}
    right = {t: monomial(y, t) for t in perms}
    return sum((monomial(x, p) * right[t] * chars[compose(inverse(t), p)]
                for p in perms for t in perms), ZERO)


def direct_probability_numerator(state, a):
    # Independently propagate each internal basis word, assembling output
    # amplitudes by final internal label. Discard all paths with collisions.
    n = len(a)
    out = {}
    for source, amp in state.items():
        for targets in product(range(n), repeat=n):
            if len(set(targets)) < n:
                continue
            word, amplitude = [None] * n, amp
            for i, row in enumerate(targets):
                word[row] = source[i]
                amplitude *= a[row][i]
            key = tuple(word)
            out[key] = out.get(key, ZERO) + amplitude
    return sum((v.conj() * v for v in out.values()), ZERO)


def permanent(a):
    return sum((monomial(a, p) for p in permutations(range(len(a)))), ZERO)


def weight_numerator(state, n, slots):
    # Equal to |slots|! * <psi, Pi_slots psi>, with no divisions.
    counter = ZERO
    for reordered in permutations(slots):
        p = list(range(n))
        for src, dst in zip(slots, reordered):
            p[src] = dst
        counter += character(state, tuple(p))
    assert counter.im == 0 and counter.re >= 0
    return counter.re


def extraction(state, n, slots):
    k = len(slots)
    x = randomish(k, n + k)
    a, b = eye(n), eye(n)
    for i, r in enumerate(slots):
        for j, c in enumerate(slots):
            a[r][c], b[r][c] = x[i][j], ONE
    coeff = weight_numerator(state, n, slots)
    assert optical_polynomial(state, a, b) == coeff * permanent(x)
    return coeff


def symmetry_depth(state, n):
    return max(k for k in range(n + 1)
               if any(weight_numerator(state, n, s)
                      for s in combinations(range(n), k)))


def antisymmetric(k):
    state = {}
    for p in permutations(range(k)):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        state[p] = Gaussian((-1)**inv)
    return state


def tensor(a, b):
    return {x+y: u*v for x, u in a.items() for y, v in b.items()}


def check_dilation(n):
    x, y = randomish(n, 1), randomish(n, 4)
    upper, lower, swap = eye(2*n), eye(2*n), eye(2*n)
    for i in range(n):
        swap[i], swap[i+n] = swap[i+n], swap[i]
        for j in range(n):
            upper[i][j+n], lower[i+n][j] = x[i][j], -y[j][i]
    a = matmul(lower, matmul(upper, swap))
    # Multiply inverse elementary layers, in reverse order.
    for i in range(n):
        for j in range(n):
            upper[i][j+n], lower[i+n][j] = -x[i][j], y[j][i]
    ainv = matmul(swap, matmul(upper, lower))
    assert matmul(a, ainv) == eye(2*n) == matmul(ainv, a)
    assert [r[:n] for r in a[:n]] == x
    assert [list(col) for col in zip(*(r[:n] for r in ainv[:n]))] == y


def main():
    general = {(0, 0, 1): Gaussian(1, 2), (0, 1, 0): Gaussian(-1, 1),
               (1, 0, 0): Gaussian(3), (1, 1, 0): Gaussian(2, -1)}
    assert character(general, (1, 2, 0)).im != 0
    anti2 = antisymmetric(2)
    states = [
        ("separable orthogonal packets", {(0, 1, 2): ONE}, 3, 3),
        ("complex entangled state", general, 3, 3),
        ("three photon alternating state", antisymmetric(3), 3, 1),
        ("antisymmetric pair with spectator", tensor(anti2, {(0,): ONE}), 3, 2),
        ("two independent antisymmetric pairs", tensor(anti2, anti2), 4, 2),
    ]
    count = 0
    for name, state, n, expected in states:
        w = unitary_numerator(n + 1)
        a = [r[:n] for r in w[:n]]
        y = [[v.conj() for v in row] for row in a]
        val = optical_polynomial(state, a, y)
        assert val == direct_probability_numerator(state, a)
        assert val.re >= 0 and val.im == 0
        if name == "three photon alternating state":
            det = sum((sign * monomial(a, p) for p, sign in state.items()), ZERO)
            assert val == factorial(n) * det.conj() * det
        for k in range(n+1):
            for s in combinations(range(n), k):
                extraction(state, n, s)
                count += 1
        assert symmetry_depth(state, n) == expected
        print(f"{name}: path probability and all restrictions pass, order {expected}")
    for n in range(1, 5):
        check_dilation(n)
    # Mixture of two projectors. Its norm and the density trace need not be one.
    mix = [(3, general), (2, antisymmetric(3))]
    w = [r[:3] for r in unitary_numerator(4)[:3]]
    wc = [[v.conj() for v in row] for row in w]
    assert sum((p * optical_polynomial(v, w, wc) for p, v in mix), ZERO) == sum(
        (p * direct_probability_numerator(v, w) for p, v in mix), ZERO)
    print(f"{count} subset restrictions, 4 block dilations and a mixed state pass.")


if __name__ == "__main__":
    main()
