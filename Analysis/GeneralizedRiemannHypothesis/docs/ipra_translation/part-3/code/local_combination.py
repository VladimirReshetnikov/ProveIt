"""Finite residue hyperplane avoidance and the signed scalar example."""
from itertools import product


def f4_mul(a, b):
    c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return c ^ 7 if c & 4 else c  # w^2+w+1=0


def main():
    # All three nonzero F_2-linear forms in two coefficients.
    forms = [(1, 0), (0, 1), (1, 1)]
    def good(i, j):
        return all(f4_mul(i, a) ^ f4_mul(j, b) for a, b in forms)
    base = [x for x in product(range(2), repeat=2) if good(*x)]
    ext = [x for x in product(range(4), repeat=2) if good(*x)]
    assert not base and len(ext) == 6

    # In Z[sqrt(-5)], square the generators of (2, 1+s).
    # (1+s)^2 = -4+2s, 2(1+s) = 2+2s, so their difference is 6.
    # Together with 4 this generates 2, proving the reverse containment.
    squares = [(4, 0), (2, 2), (-4, 2)]
    assert all(a % 2 == b % 2 == 0 for a, b in squares)
    both = tuple(squares[1][i]-squares[2][i]-squares[0][i] for i in range(2))
    assert both == (2, 0)
    assert not any(a*a+5*b*b == 2 for a,b in product(range(-2,3), repeat=2))
    print('3 residue tests: 0 common vectors over F_2, 6 over F_4; ideal square (2) checked')


if __name__ == '__main__':
    main()
