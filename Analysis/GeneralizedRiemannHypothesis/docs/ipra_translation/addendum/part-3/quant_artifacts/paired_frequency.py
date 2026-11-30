"""Exact tests of the paired-support condition and a totally real splitting polynomial."""
from itertools import permutations
from math import factorial

from signed_height import crt, eval_at, val


def constant_pairing(costs, multiplicities):
    """Self-conjugate place. Pair two directed halves, both with the given marginal."""
    labels = tuple(i for i, count in enumerate(multiplicities) for _ in range(count))
    for second in set(permutations(labels)):
        if all(len({row[t] + row[u] for t, u in zip(labels, second)}) == 1 for row in costs):
            return second
    return None


def verify_paired_prices():
    assert constant_pairing([(-2, 0), (0, -2)], (1, 1)) == (1, 0)
    assert constant_pairing([(-1, 0, 2)], (1, 1, 1)) is None
    # Separately feasible first and second row can have incompatible required pairings.
    rows = [(0, 1, 2, 3), (0, 1, 3, 2)]
    for row in rows:
        assert constant_pairing([row], (1, 1, 1, 1))
    assert constant_pairing(rows, (1, 1, 1, 1)) is None
    print("Paired support: a strict improvement, a boundary obstruction, and incompatible exact rows.")


def verify_real_split():
    for L in range(2, 8):
        primes = (2, 3, 5)
        aux = 7
        P = 1
        for p in primes:
            P *= p ** (2 * val(factorial(L - 1), p) + 1)
        b = crt(0, P, aux, aux**2)
        m = crt(1, P, 0, aux)
        if m <= b + 3:
            m += ((b + 3 - m) // (P * aux) + 1) * P * aux
        assert m > b + 3 and m % aux == 0 and (m - 1) % P == 0
        F = [1]
        for j in range(1, L + 1):
            new = [0] * (len(F) + 1)
            for i, a in enumerate(F):
                new[i] -= j*m*a
                new[i+1] += a
            F = new
        F[0] += b
        assert F[0] % (aux**2) == aux and all(c % aux == 0 for c in F[:-1])
        for j in range(1, L + 1):
            assert eval_at(F, j*m - 1) * eval_at(F, j*m + 1) < 0
            assert eval_at(F, j) % P == 0
    print("Totally real Hensel/Eisenstein helper checked in six degrees, over 2, 3 and 5.")


if __name__ == "__main__":
    verify_paired_prices()
    verify_real_split()
