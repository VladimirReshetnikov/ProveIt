"""Exact small-instance check of the parametric-QP continuation formulas.

Uses exponential active-subset enumeration as a deliberately independent exact
QP oracle; this is NOT an implementation of the imported strong-poly solver.
All calculations are rational.  Requires SymPy 1.14 or compatible.
"""
import itertools
import json
import argparse
from pathlib import Path
import sympy as S
from sympy.solvers.simplex import lpmin, lpmax


def qp(Q, c, A, b, E=None, h=None):
    """Exact strictly convex QP via independent KKT supports, small cases only."""
    n, m = Q.rows, A.rows
    E = S.zeros(0, n) if E is None else E
    h = S.zeros(0, 1) if h is None else h
    if E.row_join(h).rank() != E.rank():
        raise ValueError("inconsistent equalities")
    keep = []
    for j in range(E.rows):
        old = E[keep, :] if keep else S.zeros(0, n)
        if old.col_join(E[j, :]).rank() > old.rows:
            keep.append(j)
    E, h = E[keep, :], h[keep, :]
    r = E.rows
    for k in range(min(n-r, m)+1):
        for J in itertools.combinations(range(m), k):
            AJ = A[list(J), :] if J else S.zeros(0, n)
            bj = b[list(J), :] if J else S.zeros(0, 1)
            C, z = E.col_join(AJ), h.col_join(bj)
            if C.rank() < C.rows:
                continue
            K = Q.row_join(C.T).col_join(C.row_join(S.zeros(C.rows)))
            sol = K.inv() * (-c).col_join(z)
            x, mu = sol[:n, :], sol[n+r:, :]
            if all(v >= 0 for v in mu) and all(v >= 0 for v in b-A*x):
                return x
    raise ValueError("QP infeasible or a support case was missed")


def clean(cons):
    if any(c is S.false or c is False for c in cons):
        raise ValueError("inconsistent LP")
    return [c for c in cons if c is not S.true and c is not True]


def path(Q, c0, c1, A, b0, b1, left, right):
    t = S.Rational(left)
    right = S.Rational(right)
    x = qp(Q, c0+t*c1, A, b0+t*b1)
    segments = []
    n = Q.rows
    while t < right:
        bt = b0+t*b1
        I = [i for i in range(A.rows) if (A*x)[i] == bt[i]]
        AI = A[I, :] if I else S.zeros(0, n)
        bI = b1[I, :] if I else S.zeros(0, 1)
        g = Q*x+c0+t*c1
        if g == S.zeros(n, 1) or b1 == S.zeros(A.rows, 1):
            alpha = S.Rational(0)
        else:
            vs = S.symbols("v:"+str(n))
            v = S.Matrix(vs)
            cons = clean([(AI*v)[i] <= bI[i] for i in range(AI.rows)])
            alpha, _ = lpmin((g.T*v)[0], cons)
        d = qp(Q, c1, AI, bI, g.T, S.Matrix([alpha]))
        J = [i for i in I if (A*d)[i] == b1[i]]
        s = S.Symbol("step")
        ms = S.symbols("mu:"+str(len(J)))
        mu = S.Matrix(ms)
        normal = A[J, :].T*mu if J else S.zeros(n, 1)
        stationarity = g+s*(Q*d+c1)+normal
        cons = [s >= 0, s <= right-t]
        cons += [(A*(x+s*d))[i] <= bt[i]+s*b1[i] for i in range(A.rows)]
        cons += [m >= 0 for m in ms]
        cons += [S.Eq(v, 0) for v in stationarity]
        step, endpoint_values = lpmax(s, clean(cons))
        assert step > 0, (t, x, d, J)
        if J:
            left_cons = [v >= 0 for v in ms] + [S.Eq(v, 0) for v in g+normal]
            _, left_values = lpmin(S.Integer(0), clean(left_cons))
            left_mu = S.Matrix([left_values.get(v, S.Integer(0)) for v in ms])
            right_mu = S.Matrix([endpoint_values.get(v, S.Integer(0)) for v in ms])
        else:
            left_mu = right_mu = S.zeros(0, 1)
        full_left, full_right = S.zeros(A.rows, 1), S.zeros(A.rows, 1)
        for j, row in enumerate(J):
            full_left[row] = left_mu[j]
            full_right[row] = right_mu[j]
        for tau, point, multiplier in [(t, x, full_left), (t+step, x+step*d, full_right)]:
            assert all(v >= 0 for v in multiplier)
            assert all(v >= 0 for v in b0+tau*b1-A*point)
            assert Q*point+c0+tau*c1+A.T*multiplier == S.zeros(n, 1)
            assert all(multiplier[i]*(b0+tau*b1-A*point)[i] == 0 for i in range(A.rows))
        for ratio in [S.Rational(1, 7), S.Rational(1, 2), S.Rational(6, 7)]:
            u = t+ratio*step
            independent = qp(Q, c0+u*c1, A, b0+u*b1)
            assert independent == x+ratio*step*d
        segments.append({"left": str(t), "right": str(t+step),
                         "x_left": [str(v) for v in x],
                         "slope": [str(v) for v in d],
                         "initial_active": I, "persistent_active": J,
                         "certificate_mu_left": [str(v) for v in full_left],
                         "certificate_mu_right": [str(v) for v in full_right]})
        t, x = t+step, x+step*d
    return segments


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parent.parent/'checks'/'quadratic_paths.json')
    options = parser.parse_args()
    examples = []
    # Moving boundary with duplicate rows, simultaneous changes and final plateau.
    examples.append(("moving_redundant_box", S.eye(2), S.Matrix([-2, -1]), S.zeros(2,1),
                     S.Matrix([[1,0],[-1,0],[0,1],[0,-1],[2,0],[0,3]]),
                     S.zeros(6,1), S.Matrix([1,1,1,1,2,3]), 0, 3))
    # Fixed box, coupled coordinates; duplicate constraints and arbitrary slopes.
    examples.append(("fixed_coupled_box", S.Matrix([[2,1],[1,3]]),
                     S.Matrix([3,-1]), S.Matrix([-2,1]),
                     S.Matrix([[1,0],[-1,0],[0,1],[0,-1],[2,0]]),
                     S.Matrix([1,1,1,1,2]), S.zeros(5,1), 0, 5))
    # Lasso dual with rank-deficient design and duplicate columns.
    X = S.Matrix([[1,1,0],[0,0,1]])
    A = X.T.col_join(-X.T)
    examples.append(("rank_deficient_lasso_fit", S.eye(2), S.Matrix([-3,-2]),
                     S.zeros(2,1), A, S.zeros(6,1), S.ones(6,1), 0, 4))
    # Feasible sets lower-dimensional for every parameter; opposing equality rows.
    examples.append(("moving_affine_line", S.Matrix([[2,1],[1,2]]),
                     S.Matrix([-1,-4]), S.Matrix([1,-1]),
                     S.Matrix([[1,1],[-1,-1],[1,0],[-1,0]]),
                     S.Matrix([0,0,1,1]), S.Matrix([1,-1,0,0]), 0, 3))
    results = []
    for name, *args in examples:
        segs = path(*args)
        Q, c0, c1, A, b0, b1, lo, hi = args
        encode = lambda mat: [[str(v) for v in row] for row in mat.tolist()]
        results.append({"name":name, "segments":segs,
                        "problem": {"Q":encode(Q), "c0":encode(c0), "c1":encode(c1),
                                    "A":encode(A), "b0":encode(b0), "b1":encode(b1),
                                    "interval":[str(lo),str(hi)]},
                        "endpoint_certificates":"passed",
                        "independent_interior_checks":3*len(segs)})
    out = options.output
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"arithmetic":"exact rational", "oracle":"exponential KKT support enumeration", "results":results}, indent=2)+"\n")
    print(json.dumps({"examples":len(results), "segments":sum(len(r["segments"]) for r in results),
                      "independent_interior_checks":sum(r["independent_interior_checks"] for r in results), "output":str(out)}))


if __name__ == "__main__":
    main()
