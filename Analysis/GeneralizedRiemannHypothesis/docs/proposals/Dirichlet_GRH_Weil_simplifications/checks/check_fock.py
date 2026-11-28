"""Exact tests for the oscillator constants and the differentiated Weyl phase."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def coefficient(p, q, y):
    """<z^p, rho(y) z^q> / exp(-y^2/2) in one negative-sign coordinate."""
    if min(p, q) < 0:
        return 0
    return factorial(p) * sum(
        comb(q, j) * (-y)**(q-j) * y**(p-j) / factorial(p-j)
        for j in range(min(p, q)+1)
    )


def derivative_tests():
    # For y>0 the chosen u is -i, and H_u=i(X+partial).
    count = 0
    for p, q, y in product(range(9), range(9), [F(1,5), F(4,3), F(5), F(12,7)]):
        left = coefficient(p+1, q, y) + p * coefficient(p-1, q, y)
        right = coefficient(p, q+1, y) + q * coefficient(p, q-1, y)
        assert left - right == 2*y*coefficient(p, q, y)
        count += 1
    return count


def rising_tests():
    count = 0
    for d in range(25):
        for q in range(33):
            moment = prod(range(d+1, d+1+2*q))
            assert moment <= (F(2*d+2*q+1, 2))**(2*q)
            count += 1
    return count


def directional_checks():
    # Check the operator identity [A,C]=|u|^2 on a nondiagonal direction.
    def apply(poly, u, create):
        out = {}
        for alpha, c in poly.items():
            for i, t in enumerate(u):
                if not create and alpha[i] == 0:
                    continue
                beta = list(alpha)
                beta[i] += 1 if create else -1
                beta = tuple(beta)
                out[beta] = out.get(beta, 0) + c*t*(1 if create else alpha[i])
        return {a:c for a,c in out.items() if c}

    def norm2(p):
        return sum(c*c*prod(factorial(j) for j in a) for a,c in p.items())

    count = 0
    for n in [2, 3]:
        for d in range(9):
            u = [F(2*j-3, j+1) for j in range(n)]
            p = {a:F(1+sum((i+1)*j for i,j in enumerate(a))) *
                 (-1)**sum(a) for a in product(range(d+1),repeat=n) if sum(a) <= d}
            b = sum(t*t for t in u)
            annihilator = apply(p,u,False)
            creator = apply(p,u,True)
            assert norm2(creator) == norm2(annihilator) + b*norm2(p)
            assert norm2(annihilator) <= d*b*norm2(p)
            count += 1
    return count


if __name__ == "__main__":
    print(derivative_tests(), "exact displaced-monomial commutators")
    print(directional_checks(), "multivariate creation/annihilation checks")
    print(rising_tests(), "paired rising-factorial bounds")
