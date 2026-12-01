"""Exact checks for the polynomial finite-rectangle argument.

Exercises a split multiple zero and the scalar budget with rational arithmetic.
This uses a model polynomial, not a numerical Dirichlet zero computation.
"""
from fractions import Fraction as Q
from math import isqrt
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "disk"))
from attachment_evaluator import ZERO, ONE, add, sub, mul, neg, c  # noqa: E402


def from_roots(roots):
    coeffs = [ONE]
    for a in roots:
        result = [ZERO for _ in range(len(coeffs)+1)]
        for i, coef in enumerate(coeffs):
            result[i] = sub(result[i], mul(a,coef))
            result[i+1] = add(result[i+1],coef)
        coeffs = result
    return coeffs


def horner(coeffs, z):
    value = ZERO
    for coef in reversed(coeffs):
        value = add(mul(value,z),coef)
    return value


def inv(z):
    modulus2 = z[0]**2 + z[1]**2
    return (z[0]/modulus2, -z[1]/modulus2)


def logarithmic_derivative_checks():
    a, b = c(Q(1,2),1), c(Q(1,2), -2)
    separation = Q(1,4096)
    # One cubic and a square for F, five simple nearby zeros for P.
    model_roots = [a]*3 + [b]*2
    roots = [add(a,c(j*separation)) for j in (-1,0,1)]
    roots += [add(b,c(j*separation)) for j in (-1,1)]
    P, F = from_roots(roots), from_roots(model_roots)
    assert P != F and len(set(roots)) == 5
    derivative = [(j*u,j*v) for j,(u,v) in enumerate(P) if j]
    for z in (c(2,1),c(Q(1,4),2),c(0),c(Q(3,4),Q(6,5))):
        terms = ZERO
        for root in roots:
            terms = add(terms,inv(sub(z,root)))
        assert mul(terms,horner(P,z)) == horner(derivative,z)
    print("PASS rational polynomial with split multiplicities; exact log-derivative identity")


def budgets():
    for n in (100,127,128,511,512,1023,4096,10**9,10**16):
        L = (2*n).bit_length()
        tau = Q(1,16*L)
        assert (Q(3,2)+tau)**2 + Q(1,4) < Q(13,8)**2
        assert Q(1,4)-tau > Q(1,5)
        assert 256 + 63*(5+8)+2 < 1080
        # pi>3, D(H)<=4L, log H<=L, and log 2<1
        vertical = 720*((6+L)*4*L+4)
        zeros = Q(9,8)*24*((8+L)*4*L+16)
        assert vertical <= 5100*L**2 and zeros <= 230*L**2
        for y in (n,2*n):
            H = isqrt(y-1)+1
            q, Y = n, y+H
            J = H+6+10**6*(q+20)**2*(Y+1)**3
            assert Q(2*10**5*(q+20)**2*Y**3,H*J) < 1
            anchor = 1024*(J+12)**2
            assert (anchor-Q(1,32))**2 + (J+8)**2 < (anchor-Q(1,64))**2
    print("PASS band, contour-height clock, enclosing disk and local constant budgets")


if __name__ == "__main__":
    logarithmic_derivative_checks()
    budgets()
