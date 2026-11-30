"""Exact finite checks for the arithmetic corrections. Run with Python 3."""
from fractions import Fraction
from itertools import permutations
from math import comb


def multiply(left, right):
    return tuple(left[idx] for idx in right)


def check_conjugation():
    group = list(permutations(range(3)))
    c = (1, 0, 2)
    g = (1, 2, 0)
    weights = {g: 1, multiply(c, g): -1}
    at = lambda element: weights.get(element, 0)
    assert all(at(h) + at(multiply(c, h)) == 0 for h in group)
    assert at(g) + at(multiply(g, c)) == 1


def check_hecke_coefficients():
    # Source polynomial S(sU), integral unramified factor R(U).
    q, z, t, upto = 9, 3, 5, 4
    src = [1, 3, -2, 5, 7]
    scaling = z ** (t + 1)
    factor = [1]
    for j in range(t + 1):
        root = q ** j * z ** 2
        factor = [x - root * y for x, y in zip(factor + [0], [0] + factor)]
    rhs = [(-scaling) ** i * q ** comb(i, 2) * a for i, a in enumerate(src)]
    target_coeff = [sum(v * rhs[i-j] for j, v in enumerate(factor[:i+1]))
                    for i in range(upto+1)]
    target_hecke = [Fraction(coef, (-1) ** i * q ** comb(i, 2))
                    for i, coef in enumerate(target_coeff)]
    inverse = [1]
    for i in range(1, upto+1):
        inverse.append(-sum(factor[j] * inverse[i-j]
                            for j in range(1, min(i, len(factor)-1)+1)))
    for i, a in enumerate(src):
        recovered = sum((-1) ** (i+k) * inverse[i-k] * q ** comb(k, 2)
                        * target_hecke[k] for k in range(i+1))
        assert recovered == scaling**i * q**comb(i, 2) * a
        assert (t+1)*i + 2*comb(i, 2) == i*(t+i)


def check_shifted_flags():
    # Midpoint integration of the difference of two step functions.
    mean, cutoff = Fraction(4, 3), 5
    data = [(Fraction(-1, 2), Fraction(2, 5)), (Fraction(3), Fraction(7, 4)),
            (Fraction(5, 2), Fraction(2)), (Fraction(-6), Fraction(4))]
    for slope, loss in data:
        cuts = sorted({0, cutoff, max(0, min(cutoff, mean-slope)),
                       max(0, min(cutoff, mean-slope+loss))})
        diff = 0
        for lo, hi in zip(cuts, cuts[1:]):
            mid = Fraction(lo+hi, 2)
            diff += (hi-lo) * ((slope < mean-mid+loss) - (slope < mean-mid))
        assert 0 <= diff <= loss


if __name__ == "__main__":
    check_conjugation()
    check_hecke_coefficients()
    check_shifted_flags()
    print("Passed: conjugation example, integral Hecke inversion, filtered slope losses")
