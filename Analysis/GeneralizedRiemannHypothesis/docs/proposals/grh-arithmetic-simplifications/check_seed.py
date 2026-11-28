#!/usr/bin/env python3
"""Check the single-seed frame with exact polynomial and finite-field arithmetic.
Requires Python 3 and SymPy. Run python check_seed.py in this directory.
"""
from math import comb, gcd
import sympy as sp

X, Y = sp.symbols("X Y")


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def splitting_test_prime(q, d):
    """Split both the cyclotomic and the quadratic polynomial."""
    norm = (d + 1) // 4
    for multiple in range(1, 10000):
        p = multiple * q + 1
        if p != d and sp.isprime(p):
            roots = [a for a in range(p) if (a*a-a+norm) % p == 0]
            if len(roots) == 2:
                zeta = pow(int(sp.primitive_root(p)), multiple, p)
                return p, roots[0], zeta
    raise ArithmeticError("test prime search exhausted")


def sum_cyclotomic_conjugates(poly, q):
    """Trace in Q(zeta_q) by the Ramanujan sum on powers of zeta."""
    return sum(c * sum(t*sp.mobius(q//t) for t in sp.divisors(gcd(k, q)))
               for (k,), c in sp.Poly(poly, X, domain=sp.QQ).terms())


def check(q, d, expanded):
    require(d % 8 == 7 and sp.isprime(d) and gcd(q, d) == 1, "quadratic field")
    norm = (d + 1) // 4
    j = (q-1).bit_length()
    require(pow(norm, j, q) == 0, "q divides norm(beta)^j")
    quadratic = sp.Poly(Y*Y-Y+norm, Y)
    A_terms = sum(comb(2*j-1, e) * Y**e * (1-Y)**(2*j-1-e) for e in range(j))
    require(sp.expand(A_terms + A_terms.subs(Y, 1-Y)) == 1, "trace-one identity")
    require(sp.rem(A_terms-1, Y**j, Y) == 0, "unit residue")
    require(sp.rem(A_terms, (1-Y)**j, Y) == 0, "conjugate divisibility")
    A = sp.Poly(A_terms, Y).rem(quadratic)
    norm_A = int((A * sp.Poly(A.as_expr().subs(Y, 1-Y), Y)).rem(quadratic).as_expr())

    phi = sp.Poly(sp.cyclotomic_poly(q, X), X, domain=sp.QQ)
    coeffs = [int(phi.nth(r)) for r in range(phi.degree()+1)]
    pairs = [(r-1-i, -i, 1 if c > 0 else -1)
             for r, c in enumerate(coeffs) for i in range(r) for _ in range(abs(c))]
    kernel = sum(sign * X**a * Y**(-b) for a,b,sign in pairs)
    require(sp.expand((X-Y)*kernel - phi.as_expr() + phi.as_expr().subs(X,Y)) == 0,
            "divided difference identity")
    require(sp.expand(kernel.subs(Y, X) - phi.diff().as_expr()) == 0, "derivative")

    inv = phi.diff().invert(phi)
    inv_conj = sp.Poly(sum(c*X**((-k) % q) for (k,), c in inv.terms()), X,
                       domain=sp.QQ)
    nu = norm_A * sum_cyclotomic_conjugates((inv*inv_conj).rem(phi).as_expr(), q)
    require(nu.is_Integer and nu > 0, "positive integral orbit norm")
    B = len(pairs)
    h = int(q * (B+1) * (1+nu) + 1)
    require(h % q == 1, "corrected length congruence")
    if expanded:
        p, beta, zeta = splitting_test_prime(q, d)
        # For a column indexed by s, use zeta -> zeta^s. Its formal conjugate
        # uses beta -> 1-beta and zeta -> zeta^(-s). Multiplication by a
        # Galois automorphism rho on E/K multiplies s by a unit modulo q.
        units = [s for s in range(q) if gcd(s,q) == 1]
        def column_at(k, rho, s, conjugate):
            t = -s if conjugate else s
            root = pow(zeta, t, p)
            value = pow(root, k % q, p)
            if rho:
                denom = int(phi.diff().eval(pow(root, rho, p))) % p
                numerator = int(A.eval(1-beta if conjugate else beta)) % p
                value = value*numerator*pow(denom, -1, p)
            return value % p

        def packet_gram(s, t):
            return sum(column_at(k,rho,s,False)*column_at(k,rho,t,True)
                       for rho in [0]+units for k in range(q)) % p

        for s in units:
            for t in units:
                gram = packet_gram(s,t)
                require(gram == (q*(1+nu) if s == t else 0) % p, "base Gram")
                value = (B+1) * gram
                for k, z, sign in pairs:
                    l = column_at(z,0,s,False)
                    lc = column_at(z,0,t,True)
                    w = column_at(k,1,s,False)
                    wc = column_at(k,1,t,True)
                    value += (l+sign*w)*(lc+sign*wc) - l*lc - w*wc
                require(value % p == (h if s == t else 0) % p, "replaced Gram")
    print(f"q={q:3d}  d={d:3d}  pairs={B:4d}  nu={nu}  h={h}  passed")


if __name__ == "__main__":
    for q, d in [(6,71), (12,71), (15,239), (20,79), (24,71), (30,239), (105,839)]:
        check(q, d, expanded=q <= 30)
