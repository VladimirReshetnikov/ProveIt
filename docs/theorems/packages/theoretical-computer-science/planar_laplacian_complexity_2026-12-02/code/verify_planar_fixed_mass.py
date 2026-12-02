"""Independent exact-rational sanity check of the fixed-mass planar reduction.

This checks the smallest nontrivial ring (five terminals), not the theorem
for all sizes. It needs sympy and writes a JSON evidence file when run.
"""
import json
from pathlib import Path
import sympy as s


def lap(n, edges, conductances):
    out = s.zeros(n)
    for (a, b), c in zip(edges, conductances):
        out[a, a] += c
        out[b, b] += c
        out[a, b] -= c
        out[b, a] -= c
    return out


def main():
    b, h, d = 5, 5, 4
    # Terminals 0..4 and internal pentagon 5..9.
    disk_edges = [(j, b + j) for j in range(b)]
    disk_edges += [(b + j, b + (j + 1) % b) for j in range(b)]
    K0 = lap(10, disk_edges, [s.Integer(1)] * 10)
    A, C, D = K0[:b, :b], K0[:b, b:], K0[b:, b:]
    P = -D.inv() * C.T
    H = s.eye(b).col_join(P)
    pairs = [(i, j) for i in range(b) for j in range(i + 1, b)]
    derivatives = []
    for i, j in disk_edges:
        v = H[i, :] - H[j, :]
        derivatives.append(v.T * v)
    J = s.Matrix([[M[i, j] for M in derivatives] for i, j in pairs])
    assert J.det() != 0
    Jinv = J.inv()
    U = s.eye(d).col_join(-s.ones(1, d))
    B0 = s.eye(b) + 2 * P.T * P
    G = U.T * B0.inv() * U
    Ginv = G.inv()

    def lift(Y):
        X = U * Y * U.T
        answer = Jinv * s.Matrix([X[i, j] for i, j in pairs])
        reconstructed = s.zeros(b)
        for coefficient, derivative in zip(answer, derivatives):
            reconstructed += coefficient * derivative
        assert reconstructed == X
        return answer

    def E(i, j):
        out = s.zeros(d)
        out[i, j] = out[j, i] = 1
        return out

    shift = lift(s.eye(d) - Ginv)
    AX, AY, AZ = map(lift, [E(0, 1), E(1, 2), E(0, 2)])
    plus_edges = disk_edges
    minus_edges = [(i if i < b else i + h, j if j < b else j + h)
                   for i, j in disk_edges]
    edges = plus_edges + minus_edges
    QX = lap(15, plus_edges, AX)
    QY = lap(15, plus_edges, AY)
    QZ = lap(15, plus_edges, AZ)

    results = []
    for reciprocal in [1000, 10000, 100000]:
        t = s.Rational(1, reciprocal)
        conductances = [1 / t + x for x in shift] + [-1 / t] * 10
        Q = s.eye(15) + lap(15, edges, conductances)
        R = Q.inv()
        # [uv] d/dz log det(Q+uQX+vQY+zQZ) at u=v=z=0.
        coefficient = s.trace(R * QX * R * QY * R * QZ
                              + R * QY * R * QX * R * QZ)
        interior = Q[b:, b:]
        Schur = Q[:b, :b] - Q[:b, b:] * interior.inv() * Q[b:, :b]
        target = B0 + U * (s.eye(d) - Ginv) * U.T
        schur_error = max(abs(v) for v in Schur - target)
        results.append({
            "t": str(t),
            "mixed_log_derivative_exact": str(coefficient),
            "mixed_log_derivative_decimal": float(coefficient),
            "expected_limit": 2,
            "absolute_error": float(abs(coefficient - 2)),
            "schur_max_error": float(schur_error),
        })
    assert results[-1]["absolute_error"] < 0.05
    assert all(results[i + 1]["absolute_error"] < results[i]["absolute_error"]
               for i in range(len(results) - 1))
    output = {
        "purpose": "Independent exact-rational finite check, not a proof",
        "disk_boundary_vertices": b,
        "disk_interior_vertices": h,
        "doubled_vertices": 15,
        "doubled_edges": 20,
        "response_jacobian_determinant": str(J.det()),
        "response_jacobian_rank": J.rank(),
        "B0_positive_principal_minors": [str(B0[:i, :i].det()) for i in range(1, b + 1)],
        "G_determinant": str(G.det()),
        "finite_parameter_checks": results,
        "status": "passed",
    }
    target = Path(__file__).resolve().parent.parent / "verification" / "planar_fixed_mass_checks.json"
    target.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"status": output["status"], "jacobian_rank": J.rank(),
                      "checks": [{k:v for k,v in row.items() if k != "mixed_log_derivative_exact"}
                                 for row in results]}, indent=2))


if __name__ == "__main__":
    main()
