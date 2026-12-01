"""
Executable check of Lemma 3.1 (degree truncation) and Lemma 3.3 (roots of approximately
computed polynomials) of the paper, on small examples over F = Q, K = Q(eps).

For each example we are given
  * a circuit over K computing Ghat(y, x) in R[y, x]   (R = power series regular at eps = 0),
  * a polynomial p(y) over Q with  g(y, p(y)) = 0,  where g = Ghat mod eps, g != 0.
We run the construction in the proof of Lemma 3.3 literally (interpolation in x,
(e-1)-fold x-derivative, shift, m Newton steps with a constant denominator, truncation,
unshift), obtain a circuit over K, and verify
  (1) its output is a polynomial in y whose coefficients are regular at eps = 0;
  (2) its output is congruent to p modulo eps;
  (3) its size is at most the bound stated in Lemma 3.3.
Some examples use constants with a pole at eps = 0 inside the circuit (they cancel in the
output), as the definition of approximative complexity allows.

This is a sanity check of the construction and of the gate count; it is not a proof.
"""
import itertools
import sys
import sympy as sp
from slp import SLP, truncate, eps

x = sp.Symbol('x')


def regular_at_zero(expr, gens):
    """All coefficients (rational functions of eps) have no pole at eps = 0."""
    P = sp.Poly(sp.expand(expr), *gens, domain=sp.QQ.frac_field(eps))
    for c in P.coeffs():
        num, den = sp.fraction(sp.cancel(c.as_expr()))
        if sp.Poly(den, eps).eval(0) == 0:
            return False
    return True


def mod_eps(expr, gens):
    P = sp.Poly(sp.expand(expr), *gens, domain=sp.QQ.frac_field(eps))
    out = 0
    for mon, c in P.terms():
        c0 = sp.cancel(c.as_expr()).subs(eps, 0)
        out += c0 * sp.prod([g ** a for g, a in zip(gens, mon)])
    return sp.expand(out)


def lemma_3_3(G, out, ys, D, p, m):
    """G: SLP with variables ys (names) and 'x'; `out` its output node; D >= deg_x.
    Returns (slp, node, e, alpha) with node approximating p."""
    k = len(ys)
    ysym = [sp.Symbol(n) for n in ys]
    symbols = {n: s for n, s in zip(ys, ysym)}
    symbols['x'] = x
    Ghat = G.evaluate(out, symbols)
    assert regular_at_zero(Ghat, ysym + [x])
    g = mod_eps(Ghat, ysym + [x])
    assert g != 0 and sp.degree(sp.Poly(Ghat, x), x) <= D
    assert sp.expand(g.subs(x, p)) == 0, "p is not a root of g"

    # multiplicity e of the root p
    e, q = 0, sp.Poly(g, x, *ysym)
    lin = sp.Poly(x - p, x, *ysym)
    while True:
        quo, rem = sp.div(q, lin)
        if rem.is_zero:
            e, q = e + 1, quo
        else:
            break
    assert 1 <= e <= D
    h = sp.diff(g, x, e - 1)
    dh = sp.diff(h, x)
    assert sp.expand(h.subs(x, p)) == 0

    # a point alpha with d_x h (alpha, p(alpha)) != 0
    alpha = None
    for cand in itertools.product(range(0, 4), repeat=k):
        sub = dict(zip(ysym, cand))
        if dh.subs(x, p).subs(sub) != 0:
            alpha = cand
            break
    assert alpha is not None
    sub = dict(zip(ysym, alpha))
    beta = p.subs(sub)
    H_poly = sp.diff(Ghat, x, e - 1)
    xi = sp.cancel(sp.diff(H_poly, x).subs(sub).subs(x, beta))       # unit of R
    assert sp.cancel(xi).subs(eps, 0) != 0

    # interpolation weights  w_t = (e-1)-st derivative of the Lagrange basis on 0..D
    w = []
    for t in range(D + 1):
        lam = sp.Integer(1)
        for u in range(D + 1):
            if u != t:
                lam *= (x - u) / sp.Integer(t - u)
        w.append(sp.Poly(sp.diff(sp.expand(lam), x, e - 1), x))

    C = SLP()
    shifted = {}
    for n_, a in zip(ys, alpha):                      # k gates
        shifted[n_] = C.add(C.var(n_), C.const(a))
    phi = C.const(beta)
    for _ in range(m):                                # each step: sigma_H + 2 gates
        acc = None
        for t in range(D + 1):
            mapping = dict(shifted)
            mapping['x'] = C.const(t)
            v_t = C.embed(G, out, mapping)            # sigma gates
            coeffs = w[t].all_coeffs()                # Horner at phi: <= 2D gates
            if len(coeffs) == 0:
                coeffs = [0]
            hv = C.const(coeffs[0])
            for cf in coeffs[1:]:
                hv = C.add(C.mul(hv, phi), C.const(cf))
            term = C.mul(hv, v_t)
            acc = term if acc is None else C.add(acc, term)
        corr = C.mul(C.const(sp.cancel(1 / xi)), acc)
        phi = C.sub(phi, corr)

    T, node = truncate(C, phi, m)                     # degree <= m in y
    # unshift: y_i <- y_i - alpha_i   (k gates)
    U = SLP()
    mapping = {}
    for n_, a in zip(ys, alpha):
        mapping[n_] = U.sub(U.var(n_), U.const(a))
    final = U.embed(T, node, mapping)
    return U, final, e, alpha


def bound_3_3(m, D, sigma, k):
    return (m + 1) ** 2 * (m * (D + 1) * (sigma + 2 * D + 2) + 2 * m + k + 1) + k


def run_example(name, build, ys, D, p, m):
    G, out = build()
    U, final, e, alpha = lemma_3_3(G, out, ys, D, p, m)
    ysym = [sp.Symbol(n) for n in ys]
    val = U.evaluate(final, {n: s for n, s in zip(ys, ysym)})
    ok1 = regular_at_zero(val, ysym)
    ok2 = sp.expand(mod_eps(val, ysym) - p) == 0
    size, bnd = U.size(), bound_3_3(m, D, G.size(), len(ys))
    ok3 = size <= bnd
    print(f"{name}: sigma={G.size()} D={D} m={m} k={len(ys)} multiplicity e={e} alpha={alpha}")
    print(f"    regular at eps=0: {ok1};  output = p mod eps: {ok2};  size {size} <= bound {bnd}: {ok3}")
    return ok1 and ok2 and ok3


# ---------------------------------------------------------------------------
def ex1():
    """simple root, exact circuit: g = (x - p)(x + 1 + y1),  p = y1*y2 + y1"""
    G = SLP()
    y1, y2, X = G.var('y1'), G.var('y2'), G.var('x')
    p = G.add(G.mul(y1, y2), y1)
    a = G.sub(X, p)
    b = G.add(G.add(X, G.const(1)), y1)
    return G, G.mul(a, b)


def ex2():
    """double root plus an eps-perturbation:
       Ghat = (x-p)^2 (x + 2) + eps*(x^3*y1 + 5 + y2^4),   p = y1^2 - y2"""
    G = SLP()
    y1, y2, X = G.var('y1'), G.var('y2'), G.var('x')
    p = G.sub(G.mul(y1, y1), y2)
    a = G.sub(X, p)
    g = G.mul(G.mul(a, a), G.add(X, G.const(2)))
    y2sq = G.mul(y2, y2)
    pert = G.add(G.add(G.mul(G.mul(G.mul(X, X), X), y1), G.const(5)), G.mul(y2sq, y2sq))
    return G, G.add(g, G.mul(G.const(eps), pert))


def ex3():
    """constants with a pole at eps = 0 that cancel in the output:
       Ghat = ((x - p + 1/eps)^2 - 1/eps^2) * eps  =  eps*(x-p)^2 + 2 (x-p),
       g = 2 (x - p),   p = y1*y2*y3 + y2   (degree 3, three variables)"""
    G = SLP()
    y1, y2, y3, X = G.var('y1'), G.var('y2'), G.var('y3'), G.var('x')
    p = G.add(G.mul(G.mul(y1, y2), y3), y2)
    a = G.add(G.sub(X, p), G.const(1 / eps))
    sq = G.sub(G.mul(a, a), G.const(1 / eps ** 2))
    return G, G.mul(sq, G.const(eps))


def ex4():
    """the situation of Theorem 4.3 in miniature: p = PERM_2(y) = y1*y4 + y2*y3 is a
       triple root of  g = (x - p)^3 + 0,  perturbed by eps * (x^3 + y1^5)"""
    G = SLP()
    y = [G.var(f'y{i}') for i in range(1, 5)]
    X = G.var('x')
    p = G.add(G.mul(y[0], y[3]), G.mul(y[1], y[2]))
    a = G.sub(X, p)
    cube = G.mul(G.mul(a, a), a)
    y1sq = G.mul(y[0], y[0])
    pert = G.add(G.mul(G.mul(X, X), X), G.mul(G.mul(y1sq, y1sq), y[0]))
    return G, G.add(cube, G.mul(G.const(eps), pert))


def ex5():
    """the derivative vanishes at y = 0, so a nonzero shift alpha is needed:
       Ghat = (x - p)(x - p - y1) + eps*x^2*y2,   p = y1*y2 + 3"""
    G = SLP()
    y1, y2, X = G.var('y1'), G.var('y2'), G.var('x')
    p = G.add(G.mul(y1, y2), G.const(3))
    a = G.sub(X, p)
    g = G.mul(a, G.sub(a, y1))
    return G, G.add(g, G.mul(G.const(eps), G.mul(G.mul(X, X), y2)))


if __name__ == '__main__':
    y1, y2, y3, y4 = sp.symbols('y1 y2 y3 y4')
    results = [
        run_example('example 1', ex1, ['y1', 'y2'], 2, y1 * y2 + y1, 2),
        run_example('example 2', ex2, ['y1', 'y2'], 3, y1 ** 2 - y2, 2),
        run_example('example 3', ex3, ['y1', 'y2', 'y3'], 2, y1 * y2 * y3 + y2, 3),
        run_example('example 4', ex4, ['y1', 'y2', 'y3', 'y4'], 3, y1 * y4 + y2 * y3, 2),
        run_example('example 5', ex5, ['y1', 'y2'], 2, y1 * y2 + 3, 2),
    ]
    print('ALL CHECKS PASSED' if all(results) else 'SOME CHECK FAILED')
    sys.exit(0 if all(results) else 1)
