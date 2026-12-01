"""Reproduce scalar examples, synthesis checks, and manuscript figures."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sympy as sp
from bosonic_minimax import (g, fourier, random_unitary, correlation_floor,
                            game_value, schur_horn_orthogonal, weighted_design)

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
FIGURES = ROOT / "figures"
RESULTS.mkdir(exist_ok=True)
FIGURES.mkdir(exist_ok=True)
rng = np.random.default_rng(20261201)

# Symbolic curvature check under the exact domain x>0.
x = sp.symbols("x", positive=True)
gx = (x + 1) * sp.log(x + 1) - x * sp.log(x)
assert sp.simplify(sp.diff(gx, x, 2) + 1 / (x * (x + 1))) == 0

checks = []
for m in range(2, 8):
    for trial in range(8):
        u = random_unitary(m, rng)
        b = abs(u) ** 2
        n = rng.uniform(0.12, 5.0, m)
        k = 3
        a, maximum = n.min(), n.max()
        c = correlation_floor(u, n, k)
        v = game_value(n, k)
        deficit = v - c
        residual = b @ n - n.mean()
        dlower = k * np.dot(residual, residual) / (2 * maximum * (maximum + 1))
        dupper = k * np.dot(residual, residual) / (2 * a * (a + 1))
        energy_drop = np.dot(n, n) - np.dot(b @ n, b @ n)
        forcing = k * energy_drop / (2 * maximum * (maximum + 1))
        centered = b - np.ones((m, m)) / m
        sigma = np.linalg.norm(centered, 2)
        spectral = k * (1 - sigma ** 2) * np.sum((n - n.mean()) ** 2) / (2 * maximum * (maximum + 1))
        assert -1e-10 <= c <= v + 1e-10
        assert dlower <= deficit + 1e-10 and deficit <= dupper + 1e-10
        assert c >= forcing - 1e-10 and forcing >= spectral - 1e-10
        assert abs(correlation_floor(fourier(m), n, k) - v) < 1e-10
        assert abs(correlation_floor(np.eye(m), n, k)) < 1e-10

        # Thermal calibration: m probes, one port raised by t in each probe.
        base, t = 0.7, 1.4
        dsum = sum(game_value(base + t * np.eye(m)[j], k)
                   - correlation_floor(u, base + t * np.eye(m)[j], k)
                   for j in range(m))
        frobenius_sq = np.sum(centered ** 2)
        cal_lower = k * t ** 2 * frobenius_sq / (2 * (base + t) * (base + t + 1))
        cal_upper = k * t ** 2 * frobenius_sq / (2 * base * (base + 1))
        assert cal_lower <= dsum + 1e-10 and dsum <= cal_upper + 1e-10

        # Every diagonal reached by a complex unitary can be synthesized by real O.
        target = b @ n
        o = schur_horn_orthogonal(n, target)
        orth_error = np.linalg.norm(o @ o.T - np.eye(m))
        diag_error = np.linalg.norm(o ** 2 @ n - target)
        assert orth_error < 1e-7 and diag_error < 1e-7
        checks.append({"ports": m, "trial": trial, "floor": c, "value": v,
                       "deficit": deficit, "deficit_lower": dlower,
                       "deficit_upper": dupper, "forcing_lower": forcing,
                       "spectral_lower": spectral, "calibration_sum": dsum,
                       "calibration_lower": cal_lower, "calibration_upper": cal_upper,
                       "orthogonality_error": float(orth_error),
                       "diagonal_error": float(diag_error)})

n = np.array([0.0, 0.5, 2.0, 4.0])
w = np.array([1.0, 2.0, 3.0, 5.0])
y, o, info = weighted_design(n, w)
weighted = {"input_entropy_photon_numbers": n.tolist(), "weights": w.tolist(),
            "optimal_output_photon_numbers": y.tolist(), "real_interferometer": o.tolist(),
            **info}
assert info["diagonal_error"] < 1e-6

example_n = np.array([0.0, 1.0, 4.0])
example = {"ports": 3, "modes_per_port": 1, "n": example_n.tolist(),
           "input_entropy_nats": g(example_n).tolist(),
           "optimal_output_entropy_nats": float(g(example_n.mean())),
           "guaranteed_correlation_nats": game_value(example_n),
           "guaranteed_correlation_bits": game_value(example_n) / np.log(2)}

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "figure.dpi": 150, "savefig.bbox": "tight"})
fig, axes = plt.subplots(1, 2, figsize=(10.8, 3.8))
eta = np.linspace(0, 1, 401)
n2 = np.array([0.2, 2.0])
curve = [g(e * n2[0] + (1-e) * n2[1]) + g((1-e) * n2[0] + e * n2[1])
         - g(n2).sum() for e in eta]
axes[0].plot(eta, curve, color="#155e75", lw=2.4)
axes[0].axvline(.5, color="#b45309", ls="--", lw=1)
axes[0].scatter([.5], [game_value(n2)], color="#b45309", zorder=3)
axes[0].set(xlabel="Beam-splitter transmissivity", ylabel="Guaranteed correlation (nats)",
            title="Exact two-port guarantee")
axes[0].text(.04, .94, r"$n_1=0.2,\ n_2=2,\ k=1$", transform=axes[0].transAxes, va="top")

theta = np.linspace(0, np.pi/4, 151)
cal_data = []
for angle in theta:
    rotation = np.eye(3)
    rotation[:2, :2] = [[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]]
    u = rotation @ fourier(3)
    b = abs(u) ** 2
    fsq = np.sum((b - 1/3) ** 2)
    base, t = .7, 1.4
    ds = sum(game_value(base + t*np.eye(3)[j])
             - correlation_floor(u, base + t*np.eye(3)[j]) for j in range(3))
    cal_data.append((fsq, ds))
cal_data = np.array(cal_data)
xx = np.linspace(0, cal_data[:, 0].max(), 100)
axes[1].fill_between(xx, t*t*xx/(2*(base+t)*(base+t+1)),
                     t*t*xx/(2*base*(base+1)), color="#cbd5e1", alpha=.75,
                     label="Proved two-sided bounds")
axes[1].plot(cal_data[:,0], cal_data[:,1], color="#155e75", lw=2.4,
             label="Exact thermal probe sum")
axes[1].set(xlabel=r"Intensity deviation $\|B-J/3\|_F^2$", ylabel="Sum of probe deficits (nats)",
            title="Quantitative calibration of a three-port mixer")
axes[1].legend(frameon=False, fontsize=8)
fig.tight_layout(w_pad=2.5)
fig.savefig(FIGURES / "correlation_and_calibration.pdf")
fig.savefig(FIGURES / "correlation_and_calibration.png", dpi=180)
plt.close(fig)

report = {"status": "passed", "random_seed": 20261201,
          "interpretation": "Numerical illustrations and implementation checks, not a proof of the quantum theorem.",
          "symbolic_curvature": "g''(x)=-1/(x(x+1)) for x>0; verified symbolically",
          "scalar_cases": len(checks),
          "largest_synthesis_orthogonality_error": max(c["orthogonality_error"] for c in checks),
          "largest_synthesis_diagonal_error": max(c["diagonal_error"] for c in checks),
          "worked_example": example, "weighted_design": weighted, "checks": checks}
(RESULTS / "scalar_checks.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: report[key] for key in ("status", "scalar_cases", "largest_synthesis_orthogonality_error", "largest_synthesis_diagonal_error", "worked_example", "weighted_design")}, indent=2))
