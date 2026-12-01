#!/usr/bin/env python3
"""Exact algebraic checks for nonabelian_spin_current.tex.

Requires Python 3 and SymPy. Run from any working directory:
    python3 verification_spin_current.py

Writes verification_spin_current.json beside this script.
These checks verify finite-dimensional identities and elementary soliton
integrals, not the imported spectral theorem or the analytic proof.
"""

from __future__ import annotations

import json
from pathlib import Path
import sympy as s


checks: dict[str, dict[str, str | bool]] = {}


def check(name: str, expression: s.Expr | s.MatrixBase, description: str) -> None:
    entries = list(expression) if isinstance(expression, s.MatrixBase) else [expression]
    residuals = [s.simplify(s.expand_trig(s.expand(x))) for x in entries]
    ok = all(x == 0 for x in residuals)
    checks[name] = {"passed": ok, "description": description}
    if not ok:
        checks[name]["residual"] = str(residuals)
        raise AssertionError(f"{name}: {residuals}")


I = s.I
eye = s.eye(2)
sigma_x = s.Matrix([[0, 1], [1, 0]])
sigma_y = s.Matrix([[0, -I], [I, 0]])
sigma_z = s.Matrix([[1, 0], [0, -1]])
sigmas = [sigma_x, sigma_y, sigma_z]

# Diagonalizing R loses no generality for these unitary-covariant identities.
r1, r2 = s.symbols("r1 r2", positive=True)
j11, j22, jx, jy = s.symbols("j11 j22 jx jy", real=True)
a11, a22, ax, ay = s.symbols("a11 a22 ax ay", real=True)
R = s.diag(r1, r2)
J = s.Matrix([[j11, jx + I * jy], [jx - I * jy, j22]])
A = s.Matrix([[a11, ax + I * ay], [ax - I * ay, a22]])
Astar = s.Matrix(
    [[j11 / r1, 2 * (jx + I * jy) / (r1 + r2)],
     [2 * (jx - I * jy) / (r1 + r2), j22 / r2]]
)
Q = j11**2 / r1 + j22**2 / r2 + 4 * (jx**2 + jy**2) / (r1 + r2)
check("sylvester_inverse", (R * Astar + Astar * R) / 2 - J,
      "The inverse solves (R A + A R)/2 = J.")
check("current_penalty", s.trace(J * Astar) - Q,
      "Entry formula includes the factor four on the independent off-diagonal entry.")
check("optimizer_energy", s.trace(R * Astar**2) - Q,
      "tr(R A_*^2) = tr(J A_*) = Q_R(J).")
check("matrix_completion", 2 * s.trace(A * J) - s.trace(R * A**2)
      - Q + s.trace(R * (A - Astar)**2),
      "Exact completion of squares without assuming A, J, and R commute.")

# A rank-one density: kernel-to-support entries must remain in the penalty.
Jsing = s.Matrix([[j11, jx + I * jy], [jx - I * jy, 0]])
Rsing = s.diag(r1, 0)
Asing = s.Matrix([[j11 / r1, 2 * (jx + I * jy) / r1],
                 [2 * (jx - I * jy) / r1, 0]])
check("singular_sylvester", (Rsing * Asing + Asing * Rsing) / 2 - Jsing,
      "Pseudoinverse retains current entries joining support and kernel.")
check("singular_penalty", s.trace(Jsing * Asing)
      - (j11**2 + 4 * (jx**2 + jy**2)) / r1,
      "Rank-one penalty with the zero-zero current block set to zero.")

# Symbolic local orbitals and their derivatives; current transformation is local.
fr = s.symbols("f0:4", real=True)
fi = s.symbols("fi0:4", real=True)
gr = s.symbols("g0:4", real=True)
gi = s.symbols("gi0:4", real=True)
F = s.Matrix(2, 2, [fr[k] + I * fi[k] for k in range(4)])
G = s.Matrix(2, 2, [gr[k] + I * gi[k] for k in range(4)])
Rf = F * F.conjugate().T
Jf = (G * F.conjugate().T - F * G.conjugate().T) / (2 * I)
D = G - I * A * F
JD = (D * F.conjugate().T - F * D.conjugate().T) / (2 * I)
check("local_current_gauge", JD - Jf + (Rf * A + A * Rf) / 2,
      "Differentiating U^* psi removes S_R(A) from the matrix current.")
check("covariant_energy", s.trace(D.conjugate().T * D)
      - s.trace(G.conjugate().T * G) + 2 * s.trace(A * Jf)
      - s.trace(Rf * A**2),
      "T_A = T - 2 tr(AJ) + tr(R A^2), with the stated current sign.")

# Explicit spin-one-half formula.
n = s.symbols("n", positive=True)
j, sx, sy, sz, qx, qy, qz = s.symbols("j sx sy sz qx qy qz", real=True)
sv = s.Matrix([sx, sy, sz])
qv = s.Matrix([qx, qy, qz])
s2 = sv.dot(sv)
sq = sv.dot(qv)
a0 = (n * j - sq) / (n**2 - s2)
av = (qv - a0 * sv) / n
Rp = (n * eye + sum((sv[k] * sigmas[k] for k in range(3)), s.zeros(2))) / 2
Jp = (j * eye + sum((qv[k] * sigmas[k] for k in range(3)), s.zeros(2))) / 2
Ap = a0 * eye + sum((av[k] * sigmas[k] for k in range(3)), s.zeros(2))
check("pauli_sylvester", (Rp * Ap + Ap * Rp) / 2 - Jp,
      "Pauli-coordinate solution for positive-definite R.")
check("pauli_penalty", s.trace(Jp * Ap) - qv.dot(qv) / n
      - (n * j - sq)**2 / (n * (n**2 - s2)),
      "Q = |q|^2/n + (n j - s.q)^2/[n(n^2-|s|^2)].")
check("pauli_density_cube", s.trace(Rp**3) - (n**3 + 3 * n * s2) / 4,
      "tr(R^3) = (n^3 + 3 n |s|^2)/4.")

L = 4 / (3 * s.sqrt(3) * s.pi)
K = s.pi**2 / 4
c = (2 / (3 * L))**2
check("spectral_kinetic_constant", 4 / (27 * L**2) - K,
      "The imported L = 4/(3 sqrt(3) pi) gives K = pi^2/4.")
check("optimal_potential_constant", c - 3 * s.pi**2 / 4,
      "The optimizing potential is W = (3 pi^2/4) R^2.")

# Exact integrals after t=tanh(2a(x-b)), then t=sin(u).
u = s.symbols("u", real=True)
a = s.symbols("a", positive=True)
normalization = s.integrate(1 / s.pi, (u, -s.pi / 2, s.pi / 2))
kinetic = s.integrate(a**2 * s.sin(u)**2 / s.pi,
                      (u, -s.pi / 2, s.pi / 2))
cube_density = s.integrate(4 * a**2 * s.cos(u)**2 / s.pi**3,
                          (u, -s.pi / 2, s.pi / 2))
check("soliton_normalization", normalization - 1, "Integral g_a^2 equals one.")
check("soliton_kinetic", kinetic - a**2 / 2, "Integral |g_a'|^2 equals a^2/2.")
check("soliton_density_cube", cube_density - 2 * a**2 / s.pi**2,
      "Integral g_a^6 equals 2a^2/pi^2.")
check("soliton_saturation", kinetic - K * cube_density,
      "A normalized sqrt-sech soliton attains the density bound.")

# Avoid fragile symbolic square-root simplification by computing g''/g.
x = s.symbols("x", real=True)
log_derivative = -a * s.tanh(2 * a * x)
g_second_over_g = s.diff(log_derivative, x) + log_derivative**2
eigen_residual = -g_second_over_g - 3 * a**2 / s.cosh(2 * a * x)**2 + a**2
check("soliton_eigenvalue", s.simplify(eigen_residual.rewrite(s.exp)),
      "The soliton solves (-d^2 - 3a^2 sech^2(2ax))g = -a^2 g.")

# Exact noncommuting, zero-charge-current family.
theta, v = s.symbols("theta v", real=True)
U = s.cos(theta) * eye + I * s.sin(theta) * sigma_x
Re = U * s.diag(r1, r2) * U.conjugate().T
Ae = v * sigma_x
Je = v * (r1 + r2) * sigma_x / 2
check("example_unitarity", U.conjugate().T * U - eye,
      "U = exp(i theta sigma_x) is unitary.")
check("example_current", (Re * Ae + Ae * Re) / 2 - Je,
      "The rotating two-channel example has J = v(r1+r2)sigma_x/2.")
check("example_zero_charge", s.trace(Je), "Its total charge current is zero.")
check("example_penalty", s.trace(Re * Ae**2) - v**2 * (r1 + r2),
      "Its exact matrix-current cost density is v^2(r1+r2).")
commutator = Re * Je - Je * Re
check("example_noncommutativity", s.trace(commutator.conjugate().T * commutator)
      - v**2 * (r1 + r2)**2 * (r1 - r2)**2 / 2,
      "Squared Hilbert-Schmidt norm of [R,J] is positive when profiles differ.")

g1, g2, h1, h2 = s.symbols("g1 g2 h1 h2", real=True)
Fe = U * s.diag(g1, g2)
Ge = I * v * sigma_x * Fe + U * s.diag(h1, h2)
check("example_energy", s.trace(Ge.conjugate().T * Ge)
      - (h1**2 + h2**2 + v**2 * (g1**2 + g2**2)),
      "Local energy is scalar derivative energy plus the matrix-current cost.")

payload = {
    "all_passed": all(c["passed"] for c in checks.values()),
    "number_of_checks": len(checks),
    "sympy_version": s.__version__,
    "scope": "Exact algebra and elementary integrals only; no spectral or Lean verification.",
    "checks": checks,
}
output = Path(__file__).with_name("verification_spin_current.json")
output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"all_passed": payload["all_passed"],
                  "number_of_checks": len(checks), "output": str(output)}, indent=2))
