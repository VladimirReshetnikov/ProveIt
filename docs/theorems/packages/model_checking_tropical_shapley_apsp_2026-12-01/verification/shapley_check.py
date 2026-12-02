#!/usr/bin/env python3
"""Checks for Section 4 (Shapley's concurrent discounted games).

Exact rational arithmetic throughout (matrix games are solved by the
Shapley-Snow kernel enumeration).  The script checks, on random games,

  (a) Lemma 4.1: the rescaled Shapley operator f(x) = T(Bx)/B maps the cube
      [-1,1]^S into itself and is a beta-contraction in the max norm;
  (b) the bit-length claim behind the oracle: f(x) is rational with size
      polynomial in the sizes of x and of the game;
  (c) Proposition 4.3: stationary strategies read off from an eps'-approximate
      value vector guarantee v* - 2 eps'/(1-beta);
  (d) Remark 4.4: an explicit one-state game with an irrational value.

Pure Python, no dependencies.
"""
import random
from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt


def solve(Mx, rhs):
    """Gaussian elimination over Q; returns None if singular."""
    n = len(Mx)
    a = [row[:] + [r] for row, r in zip(Mx, rhs)]
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return None
        a[c], a[piv] = a[piv], a[c]
        inv = 1 / a[c][c]
        a[c] = [e * inv for e in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [e - f * g for e, g in zip(a[r], a[c])]
    return [a[r][n] for r in range(n)]


def matrix_game(M):
    """Value and optimal mixed strategies (row player maximises), exactly."""
    m, n = len(M), len(M[0])
    shift = 1 - min(min(r) for r in M)          # make all entries positive
    P = [[e + shift for e in r] for r in M]
    for k in range(1, min(m, n) + 1):
        for I in combinations(range(m), k):
            for J in combinations(range(n), k):
                Bm = [[P[i][j] for j in J] for i in I]
                # y: B y = v 1, sum y = 1 ;  x: B^T x = v 1, sum x = 1
                ys = solve(Bm, [Fr(1)] * k)
                xs = solve([list(c) for c in zip(*Bm)], [Fr(1)] * k)
                if ys is None or xs is None or sum(ys) == 0:
                    continue
                v = 1 / sum(ys)
                y = [Fr(0)] * n
                x = [Fr(0)] * m
                for j, e in zip(J, ys):
                    y[j] = e * v
                for i, e in zip(I, xs):
                    x[i] = e * v
                if min(x) < 0 or min(y) < 0:
                    continue
                if all(sum(P[i][j] * y[j] for j in range(n)) <= v for i in range(m)) and \
                   all(sum(x[i] * P[i][j] for i in range(m)) >= v for j in range(n)):
                    return v - shift, x, y
    raise AssertionError('no kernel found')


class Game:
    def __init__(self, rng, S, na, nb, beta, R=5):
        self.S, self.na, self.nb, self.beta, self.R = S, na, nb, beta, R
        self.r = [[[Fr(rng.randint(-R, R)) for _ in range(nb)] for _ in range(na)] for _ in range(S)]
        self.p = []
        for s in range(S):
            rows = []
            for a in range(na):
                row = []
                for b in range(nb):
                    w = [rng.randint(0, 3) for _ in range(S)]
                    if sum(w) == 0:
                        w[rng.randrange(S)] = 1
                    row.append([Fr(x, sum(w)) for x in w])
                rows.append(row)
            self.p.append(rows)

    def local(self, s, v):
        return [[self.r[s][a][b] + self.beta * sum(q * x for q, x in zip(self.p[s][a][b], v))
                 for b in range(self.nb)] for a in range(self.na)]

    def T(self, v):
        return [matrix_game(self.local(s, v))[0] for s in range(self.S)]

    def T_sigma(self, sigma, v):
        """Min best-responds to the stationary strategy sigma of Max."""
        out = []
        for s in range(self.S):
            M = self.local(s, v)
            out.append(min(sum(sigma[s][a] * M[a][b] for a in range(self.na))
                           for b in range(self.nb)))
        return out


def sup(u, v):
    return max(abs(a - b) for a, b in zip(u, v))


def bits(q):
    return q.numerator.bit_length() + q.denominator.bit_length()


def main():
    rng = random.Random(1953)
    worst_ratio = Fr(0)
    max_bits_ratio = 0.0
    for trial in range(60):
        S, na, nb = rng.randint(1, 3), rng.randint(1, 3), rng.randint(1, 3)
        beta = Fr(rng.randint(1, 15), 16)
        g = Game(rng, S, na, nb, beta)
        B = Fr(g.R) / (1 - beta)

        def f(x):
            return [t / B for t in g.T([B * e for e in x])]

        for _ in range(6):
            x = [Fr(rng.randint(-64, 64), 64) for _ in range(S)]
            y = [Fr(rng.randint(-64, 64), 64) for _ in range(S)]
            fx, fy = f(x), f(y)
            assert max(abs(e) for e in fx) <= 1                       # (a) cube
            if x != y:
                ratio = sup(fx, fy) / sup(x, y)
                assert ratio <= beta                                  # (a) contraction
                worst_ratio = max(worst_ratio, ratio / beta)
            size_in = sum(bits(e) for e in x) + sum(
                bits(e) for s in range(S) for a in range(na) for b in range(nb)
                for e in [g.r[s][a][b]] + g.p[s][a][b]) + bits(beta)
            max_bits_ratio = max(max_bits_ratio, max(bits(e) for e in fx) / size_in)

        # (c) approximate values -> near-optimal stationary strategies
        v = [Fr(0)] * S
        for _ in range(60):                       # coarse value iteration
            v = [Fr(round(float(e) * 2 ** 40), 2 ** 40) for e in g.T(v)]
        resid = sup(g.T(v), v)                    # exact a-posteriori residual
        err = resid / (1 - beta)                  # ||v - v*|| <= resid/(1-beta)
        eps1 = Fr(1, 8)
        vhat = [e + Fr(rng.randint(-1000, 1000), 1000) * eps1 for e in v]
        epsp = eps1 + err                         # ||vhat - v*|| <= epsp
        sigma = [matrix_game(g.local(s, vhat))[1] for s in range(S)]
        w = [Fr(0)] * S
        for _ in range(60):
            w = [Fr(round(float(e) * 2 ** 40), 2 ** 40) for e in g.T_sigma(sigma, w)]
        werr = sup(g.T_sigma(sigma, w), w) / (1 - beta)
        for s in range(S):
            # guaranteed payoff w_sigma >= v* - 2 eps'/(1-beta)
            assert w[s] + werr >= v[s] - err - 2 * epsp / (1 - beta), (trial, s)
    print('(a) cube invariance and beta-contraction verified; largest observed '
          f'Lipschitz ratio / beta = {float(worst_ratio):.4f}')
    print(f'(b) max bits(f(x)_s) / bits(input) over all samples = {max_bits_ratio:.3f}')
    print('(c) strategy guarantee v* - 2 eps\'/(1-beta) verified on all games')

    # (d) an explicit one-state game with irrational value (beta = 1/2).
    # State s: rewards [[3, 0], [0, 1]]; action pair (1,1) stays in s, every
    # other pair moves to an absorbing state of value 0.
    beta = Fr(1, 2)
    # local game [[3 + v/2, 0], [0, 1]] has no saddle for v > -6; its value is
    # (3 + v/2) / (4 + v/2), so v solves v^2 + 7 v - 6 = 0, v = (-7 + sqrt 73)/2.
    disc = 49 + 24
    assert isqrt(disc) ** 2 != disc
    v = Fr(0)
    for _ in range(200):
        v = matrix_game([[3 + beta * v, Fr(0)], [Fr(0), Fr(1)]])[0]
    root = (-7 + 73 ** 0.5) / 2
    assert abs(float(v) - root) < 1e-12
    assert abs(float(v) ** 2 + 7 * float(v) - 6) < 1e-9
    print(f'(d) one-state example: value = (sqrt(73) - 7)/2 = {root:.12f} (irrational)')
    print('OK')


if __name__ == '__main__':
    main()
