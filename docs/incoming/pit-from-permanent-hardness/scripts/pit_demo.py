"""
Toy illustration of the black-box identity test of Corollary 4.4 / Corollary 5.5.

The guarantee of the paper is asymptotic and needs m so large that PERM_m is hard for the
circuits under test; with the toy value m = 2 used here there is NO guarantee (PERM_2 is
easy).  The script only shows the mechanics: the polynomials are accessed as black boxes
and are evaluated at points G(z), z in {0..d}^U.  A full run would enumerate all
(d+1)^|U| seeds; here we take the first seeds in lexicographic order that are not
identically zero on a block, plus pseudo-random seeds, and stop at the first nonzero value.
"""
import itertools
import random
from generator import Generator


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(n))


def black_boxes(n):
    """(name, degree bound d, callable Z^n -> Z, is_zero_polynomial)"""
    bb = []
    bb.append(("x1*x2 - x3*x4", 2, lambda a: a[0] * a[1] - a[2] * a[3], False))
    bb.append(("(x1+x2)^2 - x1^2 - 2 x1 x2 - x2^2", 2,
               lambda a: (a[0] + a[1]) ** 2 - a[0] ** 2 - 2 * a[0] * a[1] - a[1] ** 2, True))
    bb.append(("det of 3x3 matrix of x1..x9", 3,
               lambda a: det([list(a[0:3]), list(a[3:6]), list(a[6:9])]), False))
    bb.append(("det(A)det(B) - det(AB), A,B 2x2 in x1..x8", 4,
               lambda a: det([[a[0], a[1]], [a[2], a[3]]]) * det([[a[4], a[5]], [a[6], a[7]]])
               - det([[a[0] * a[4] + a[1] * a[6], a[0] * a[5] + a[1] * a[7]],
                      [a[2] * a[4] + a[3] * a[6], a[2] * a[5] + a[3] * a[7]]]), True))
    bb.append(("prod_{i<j<=5} (x_i - x_j)   (Vandermonde)", 10,
               lambda a: __import__('math').prod(a[i] - a[j] for i in range(5) for j in range(i + 1, 5)), False))
    bb.append(("x_n^3 - x_1 x_2 x_3", 3, lambda a: a[n - 1] ** 3 - a[0] * a[1] * a[2], False))
    return bb


if __name__ == '__main__':
    n = 12
    gen = Generator(2, n)
    print(f"m=2, n={n}: q={gen.q}, r={gen.r}, seed length ell={gen.ell}")
    rng = random.Random(0)
    for name, d, f, is_zero in black_boxes(n):
        seeds = [tuple(rng.randint(0, d) for _ in range(gen.ell)) for _ in range(300)]
        found = None
        for z in seeds:
            v = f(gen(z))
            if v != 0:
                found = (z, v)
                break
        verdict = "NONZERO (witness found)" if found else "no nonzero value on the sampled part of the hitting set"
        ok = (found is None) == is_zero
        print(f"  {name:45s} d={d:2d}: {verdict}   [{'as expected' if ok else 'UNEXPECTED'}]")
