"""
The generator G_{m,n} of Definition 4.1 of the paper and the hitting set of Corollary 4.4.

    q   = least prime >= m^2
    r   = least integer >= 1 with q^r >= n
    A   = {0, ..., m^2 - 1}  (a subset of F_q, identified with [m] x [m])
    U   = A x F_q            (the seed variables z_u, u in U;  |U| = m^2 q < 2 m^4)
    S_i = {(a, phi_i(a)) : a in A},  phi_i = i-th polynomial of degree < r over F_q
    G_i(z) = PERM_m( z restricted to S_i )

Hitting set:  H = G_{m,n}( {0,...,d}^U ),  a subset of Z^n.
"""
import itertools
from fractions import Fraction


def is_prime(t):
    if t < 2:
        return False
    i = 2
    while i * i <= t:
        if t % i == 0:
            return False
        i += 1
    return True


def design(m, n):
    """Returns (q, r, sets): sets[i] is the list of the m^2 points (a, phi_i(a)) of S_i,
    ordered by a, so that position a corresponds to matrix entry (a // m, a % m)."""
    assert m >= 2 and n >= 1
    q = m * m
    while not is_prime(q):
        q += 1
    r = 1
    while q ** r < n:
        r += 1
    sets = []
    for i in range(n):
        coeffs, t = [], i                      # base-q digits of i = coefficients of phi_i
        for _ in range(r):
            coeffs.append(t % q)
            t //= q
        S = []
        for a in range(m * m):
            val = 0
            for c in reversed(coeffs):         # Horner in F_q
                val = (val * a + c) % q
            S.append((a, val))
        sets.append(S)
    return q, r, sets


def permanent(M):
    """Ryser's formula; exact (ints or Fractions)."""
    m = len(M)
    total = 0
    for mask in range(1, 1 << m):
        prod = 1
        for i in range(m):
            s = 0
            for j in range(m):
                if mask >> j & 1:
                    s += M[i][j]
            prod *= s
            if prod == 0:
                break
        if (m - bin(mask).count('1')) % 2:
            total -= prod
        else:
            total += prod
    return total


class Generator:
    def __init__(self, m, n):
        self.m, self.n = m, n
        self.q, self.r, self.sets = design(m, n)
        self.universe = [(a, b) for a in range(m * m) for b in range(self.q)]
        self.index = {u: j for j, u in enumerate(self.universe)}
        self.ell = len(self.universe)

    def __call__(self, z):
        """z: sequence of length ell (values of the seed variables).  Returns G(z) in Z^n."""
        m = self.m
        out = []
        for S in self.sets:
            M = [[z[self.index[S[i * m + j]]] for j in range(m)] for i in range(m)]
            out.append(permanent(M))
        return out

    def hitting_set(self, d):
        """Lazily enumerates G({0..d}^U).  It has (d+1)^ell points; only toy parameters
        can be enumerated completely."""
        for z in itertools.product(range(d + 1), repeat=self.ell):
            yield self(z)


def check_design(m, n):
    q, r, sets = design(m, n)
    assert m * m <= q < 2 * m * m, "Bertrand"
    assert q ** r >= n and (r == 1 or q ** (r - 1) < n)
    assert all(len(set(S)) == m * m for S in sets)
    worst = 0
    as_sets = [set(S) for S in sets]
    for i in range(n):
        for j in range(i):
            worst = max(worst, len(as_sets[i] & as_sets[j]))
    assert worst <= r - 1, (worst, r)
    assert 2 ** r <= 2 * n ** 0.5 + 1e-9 or n == 1, "2^r <= 2 sqrt(n)  (Lemma 4.2)"
    ell = m * m * q
    assert ell < 2 * m ** 4
    return q, r, ell, worst


if __name__ == '__main__':
    print(" m     n     q  r   ell   max |S_i ∩ S_j|   (must be <= r-1)")
    for m, n in [(2, 1), (2, 5), (2, 6), (2, 25), (2, 26), (2, 125), (2, 300),
                 (3, 11), (3, 12), (3, 121), (3, 122), (3, 500),
                 (4, 17), (4, 289), (4, 290), (4, 800), (5, 29), (5, 841), (5, 1000),
                 (6, 37), (6, 1369), (6, 1500), (7, 53), (7, 2000)]:
        q, r, ell, worst = check_design(m, n)
        print(f"{m:2d} {n:5d} {q:5d} {r:2d} {ell:5d}   {worst}")
    print("design properties verified for all listed parameters")
