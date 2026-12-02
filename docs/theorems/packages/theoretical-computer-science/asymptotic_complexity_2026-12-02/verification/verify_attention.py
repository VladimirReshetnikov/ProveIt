"""Exact finite checks for the scalar attention-loss note.

These checks verify the derivative identity in one small format and the
displayed exponent arithmetic.  They do not verify the imported
rectangular-multiplication theorem, asymptotic bounds, or novelty.
Requires sympy.  Run: python3 verify_attention.py
"""
import json
from pathlib import Path
import sympy as sp


def main():
    m, n, d = 2, 3, 2
    Q = sp.Matrix(m, d, lambda i, k: sp.Symbol(f"q_{i}_{k}", real=True))
    K = sp.Matrix(n, d, lambda j, k: sp.Symbol(f"k_{j}_{k}", real=True))
    free = sp.Matrix(m, n - 1, lambda i, j: sp.Symbol(f"p_{i}_{j}", real=True))
    P = sp.Matrix(m, n, lambda i, j: free[i, j] if j < n - 1
                  else 1 - sum(free[i, u] for u in range(n - 1)))
    S = Q * K.T
    loss = sum(sp.log(sum(sp.exp(S[i, j]) for j in range(n)))
               for i in range(m)) - sum(P[i, j] * S[i, j]
                                        for i in range(m) for j in range(n))
    gradient_checks = 0
    mixed_checks = 0
    for i in range(m):
        for j in range(n - 1):
            gp = sp.diff(loss, free[i, j])
            assert sp.expand(gp + S[i, j] - S[i, n - 1]) == 0
            gradient_checks += 1
            for u in range(m):
                for a in range(d):
                    for v in range(n):
                        for b in range(d):
                            actual = sp.diff(gp, Q[u, a], K[v, b])
                            expected = -int(i == u) * int(a == b) * (
                                int(j == v) - int(v == n - 1))
                            assert actual == expected
                            mixed_checks += 1
    H = sp.Matrix(m, n - 1,
                  lambda i, j: sp.Symbol(f"h_{i}_{j}", real=True))
    U = sp.Matrix(m, d, lambda i, a: sp.Symbol(f"u_{i}_{a}", real=True))
    V = sp.Matrix(n - 1, d,
                  lambda j, a: sp.Symbol(f"v_{j}_{a}", real=True))
    contracted = -sum(H[i, j] * U[i, a] * V[j, a]
                      for i in range(m) for j in range(n - 1) for a in range(d))
    assert sp.expand(contracted + sp.trace(U * V.T * H.T)) == 0

    def psi(r):
        if r <= sp.Rational(1, 2):
            return sp.Integer(2)
        return 1 + r + 1 / (4 * r)

    table = {str(r): str(psi(r)) for r in
             [sp.Integer(0), sp.Rational(1, 4), sp.Rational(1, 2),
              sp.Rational(3, 4), sp.Integer(1)]}
    assert table == {"0": "2", "1/4": "2", "1/2": "2",
                     "3/4": "25/12", "1": "9/4"}
    r = sp.Symbol("r", positive=True)
    assert sp.simplify((1 + r + 1/(4*r)) - 2 - (2*r-1)**2/(4*r)) == 0
    assert sp.diff(1+r+1/(4*r), r).subs(r, sp.Rational(1, 2)) == 0

    report = {
        "status": "passed",
        "format": {"queries": m, "keys": n, "head_dimension": d},
        "exact_label_gradient_identities": gradient_checks,
        "exact_mixed_third_derivative_entries": mixed_checks,
        "restricted_tensor_trace_identity": True,
        "exponent_table": table,
        "excess_above_quadratic_identity": True,
        "right_derivative_at_half": "0",
        "scope": "Finite symbolic identities only; imported asymptotic results assumed.",
    }
    output = Path(__file__).with_name("attention_verification.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
