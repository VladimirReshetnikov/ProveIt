"""Exact arithmetic behind the finite-difference window theorem."""
from fractions import Fraction as Q
from math import comb, factorial, ceil


def window_threshold(b, C, M, r):
    C, M, r = map(Q, (C, M, r))
    if type(b) is not int or b < 0 or min(C, M) < 1 or not 0 < r <= 1:
        raise ValueError("inadmissible window inputs")
    n = 2*b+16
    mass = Q(1, 9*(1 << n))
    K = (n+1)/r
    D = 4*M*(1 << n)*K**n + 2*C*(2+3*factorial(n+2))
    a = ceil(2+2*K+8*D/mass)
    return max(a*a, 96*factorial(b+9))


def test():
    for n in range(26):
        for k in range(n+1):
            exact = sum((-1)**j*comb(n,j)*(j+1)**k for j in range(n+1))
            assert exact == (0 if k < n else (-1)**n*factorial(n))
    # H(z)=1/(1+z), the Laplace transform of exp(-v).
    for n in range(1,10):
        t = Q(1, 8*(n+1))
        measured = t*sum((-1)**j*comb(n,j)/(1+(j+1)*t) for j in range(n+1))
        exact = factorial(n)*t**(n+1)
        for j in range(n+1):
            exact /= 1+(j+1)*t
        assert measured == exact
        assert measured <= 2*(2**n)*(n+1)**n*t**(n+1)
    for b in (0,1,2,12):
        bound = window_threshold(b, 2, 3, Q(1,8))
        print(f"b={b}: explicit A threshold has {bound.bit_length()} bits")
    print("PASS finite differences, signed kernel transform, threshold arithmetic")


if __name__ == "__main__":
    test()
