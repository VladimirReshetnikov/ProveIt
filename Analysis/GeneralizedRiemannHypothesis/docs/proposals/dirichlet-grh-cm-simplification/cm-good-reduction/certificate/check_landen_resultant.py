#!/usr/bin/env python3
"""Exact tests for the integral Landen cycle polynomial. Requires SymPy."""
from itertools import product
import sympy as sp

X, Y, Z, T, c = sp.symbols("X Y Z T c")


def edge(X, Y, c):
    """Transition from scaled coordinate Y to its successor X."""
    return X**2 + Y * (Y - c) * (X - c)


def norm_by_power_sums(poly, d, param):
    """Compute the norm at r,s with r+s=S and rs=cS."""
    S = sp.Symbol("S")
    coeff = sp.Poly(poly, Y).all_coeffs()[::-1]
    powers = [sp.Integer(2), S]
    for _ in range(2, d + 1):
        powers.append(sp.expand(S * powers[-1] - param*S * powers[-2]))
    value = sum(coeff[j]**2 * (param*S)**j for j in range(d + 1))
    value += sum(coeff[i] * coeff[j] * (param*S)**j * powers[i-j]
                 for i in range(1, d + 1) for j in range(i))
    return sp.expand(sp.expand(value).subs(S, -Y * (Y-param)))


def periodic_polys(param, last):
    f = edge(X, Y, param)
    poly = sp.expand(f)
    answers = {}
    for n in range(1, last + 1):
        d = 2**n
        px, py = sp.Poly(poly, X), sp.Poly(poly, Y)
        assert (px.degree(), px.LC()) == (d, 1)
        assert py.degree() == d
        assert sp.expand(py.LC() - (X-param)*X**(d-2)) == 0
        assert sp.expand(poly.subs(Y, 0)) == X**d
        assert sp.expand(poly.subs(Y, param)) == X**d
        diag = sp.Poly(poly.subs({X: T, Y: T}), T)
        assert (diag.degree(), diag.LC()) == (2*d-1, 1)
        answers[n] = diag.as_expr()
        if n < last:
            resultant = sp.resultant(edge(Z, Y, param), poly.subs(Y, Z), Z)
            alternate = norm_by_power_sums(poly, d, param)
            assert sp.Poly(resultant - alternate, X, Y).is_zero
            poly = alternate
    return answers


def check_finite_field(p, param, polys):
    """Include only w-entries different from 0 and 1, as in the CM proof."""
    count = 0
    for n, poly in polys.items():
        diag = sp.Poly(poly, T, modulus=p)
        for cycle in product(range(2, p), repeat=n):
            if any((y**2 - param*x*(x-1)*(1-y)) % p
                   for x, y in zip(cycle, cycle[1:] + cycle[:1])):
                continue
            count += 1
            product_delta = 1
            for i, w in enumerate(cycle):
                succ = cycle[(i+1) % n]
                inv = pow(w, -1, p)
                assert diag.eval(param*w) % p == diag.eval(param*inv) % p == 0
                delta = param*(w-1)**2 * inv % p
                H = w**2 * pow(w-1, -1, p)
                next_H = succ**2 * pow(succ-1, -1, p)
                assert (next_H + delta*H) % p == 0
                product_delta = product_delta * delta % p
            assert product_delta == (-1)**n % p
    return count


if __name__ == "__main__":
    s = periodic_polys(c, 3)
    numerical = periodic_polys(16, 4)
    print("Symbolic c, degrees:", [sp.degree(f, T) for f in s.values()])
    print("c=16, degrees:", [sp.degree(f, T) for f in numerical.values()])
    print("P1(T) =", sp.factor(s[1]))
    print("P2(T)/P1(T) =", sp.factor(sp.cancel(s[2] / s[1])))
    cases = [(p, a) for p in (2, 3, 5, 7, 11, 13, 17)
             for a in (0, 1, 3, 16)]
    total = sum(check_finite_field(p, a, {n: f.subs(c, a) for n, f in s.items()})
                for p, a in cases)
    print(f"Verified {total} based cycles of lengths 1 through 3 in "
          f"{len(cases)} finite-field parameter cases.")
