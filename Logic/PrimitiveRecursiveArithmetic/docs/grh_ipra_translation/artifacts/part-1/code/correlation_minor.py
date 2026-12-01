"""Gram certification, an invisible isotypic component, and a split-prime control."""
from fractions import Fraction
from itertools import permutations, product


GROUP = tuple(permutations(range(3)))
IDENTITY = (0, 1, 2)


def compose(a, b):
    return tuple(a[b[i]] for i in range(3))


def inverse(a):
    return tuple(a.index(i) for i in range(3))


def sign(g):
    return (-1) ** sum(g[i] > g[j] for i in range(3) for j in range(i + 1, 3))


def action(g, v):
    """Natural three coordinates plus sign representations."""
    return tuple(v[j] for j in inverse(g)) + tuple(sign(g) * a for a in v[3:])


def minus_average(v):
    orbit = [action(g, v) for g in GROUP]
    return tuple(a - sum(w[i] for w in orbit) / len(GROUP) for i, a in enumerate(v))


def inner(x, y):
    return sum(a * b for a, b in zip(x, y))


def correlation(t):
    def coefficient(u):
        return int(u == IDENTITY) - Fraction(1, len(GROUP))

    return sum(coefficient(u) * int(compose(u, t)[0] == 0) for u in GROUP)


def main():
    for t in GROUP:
        assert correlation(t) == int(t[0] == 0) - Fraction(1, 3)
    for k in (0, 1, 4):
        first = (Fraction(1),) + (Fraction(0),) * (2 + k)
        e_first = minus_average(first)
        for g, h in product(GROUP, repeat=2):
            assert inner(action(g, e_first), action(h, e_first)) == correlation(compose(inverse(g), h))
        # The trace of an idempotent is its characteristic-zero rank.
        basis = [tuple(Fraction(i == j) for i in range(3 + k)) for j in range(3 + k)]
        assert sum(minus_average(v)[i] for i, v in enumerate(basis)) == 2 + k
    chosen = (IDENTITY, (1, 0, 2))
    matrix = [[3 * correlation(compose(inverse(g), h)) for h in chosen] for g in chosen]
    assert matrix == [[2, -1], [-1, 2]]
    determinant = matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    assert determinant == 3 and determinant % 5 == 3

    # Pair y_1=1, y_2=i in the same complex line. At a prime above 5, i maps to 2.
    # Gram rows in characteristic zero: (1,i), (-i,1). Conjugate BEFORE reduction.
    residue_i = 2
    assert residue_i**2 % 5 == 4
    correct_det = (1 - residue_i * (-residue_i)) % 5
    false_det = (1 - residue_i * residue_i) % 5
    assert correct_det == 0 and false_det == 2
    print("All S3 correlation identities passed in target dimensions 2, 3 and 6.")
    print("Two selected columns give determinant 3 mod 5 after clearing denominators.")
    print("Gaussian rank-one control: correct det=0; false residue conjugation gives det=2 mod 5.")


if __name__ == "__main__":
    main()
