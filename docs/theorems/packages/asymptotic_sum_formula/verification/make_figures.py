"""make_figures.py -- produces paper/fig_exponent.pdf and paper/fig_simplex.pdf"""
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mmsum import omega_sorted, surface_point, D

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper")
plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm"})

# ---- Figure 1: omega(1,1,kappa) ------------------------------------------------
k = np.linspace(0.0, 2.0, 801)
om = np.array([omega_sorted(1, 1, t) for t in k])
triv = np.maximum(2.0, 1.0 + k)
fig, ax = plt.subplots(figsize=(4.4, 2.9))
ax.plot(k, om, color="#1f4e79", lw=1.8, label=r"$\omega(1,1,\kappa)=1+\kappa+\frac{1}{4\kappa}$ for $\kappa\geq\frac{1}{2}$")
ax.plot(k, triv, color="#888888", lw=1.0, ls="--", label=r"largest leg: $\max(2,\,1+\kappa)$")
kk = np.linspace(0.5, 1.0, 50)
ax.plot(kk, 2 + (kk - 0.5) / 2, color="#b03a2e", lw=1.0, ls=":", label=r"chord from $\alpha=\frac{1}{2}$ to $\omega=\frac{9}{4}$")
ax.plot([0.5, 1.0], [2.0, 2.25], "o", color="#1f4e79", ms=3.5)
ax.annotate(r"$\alpha=\frac{1}{2}$", (0.5, 2.0), textcoords="offset points", xytext=(-4, -14), ha="center")
ax.annotate(r"$\omega=\frac{9}{4}$", (1.0, 2.25), textcoords="offset points", xytext=(-16, 6), ha="center")
ax.set_xlabel(r"$\kappa$")
ax.set_ylabel("exponent")
ax.set_xlim(0, 2)
ax.set_ylim(1.9, 3.2)
ax.legend(frameon=False, loc="upper left", fontsize=8)
ax.grid(alpha=0.25, lw=0.5)
fig.tight_layout()
fig.savefig(os.path.join(out, "fig_exponent.pdf"))
plt.close(fig)

# ---- Figure 2: the curved simplex, cross-section a1 = a2 and radial profile -----
fig, axes = plt.subplots(1, 2, figsize=(6.2, 2.8))
ax = axes[0]
# cross-section a1 = a2 = t/2, a3 = s : boundary curve D = 1
ts, ss = [0.0], [1.0]
for w3 in np.linspace(0.999, 0.001, 600):
    w1 = (1 - w3) / 2
    a = surface_point(w1, w1)
    ts.append(a[0] + a[1]); ss.append(a[2])
ts.append(1.0); ss.append(0.0)
ax.fill_between(ts, 0, ss, color="#cfe0f1", lw=0)
ax.plot(ts, ss, color="#1f4e79", lw=1.8, label=r"$a_1+a_2+a_3-\eta(a)=1$")
ax.plot([0, 1], [1, 0], color="#888888", lw=1.0, ls="--", label=r"$a_1+a_2+a_3=1$")
ax.plot([0.75], [0.375], "o", color="#b03a2e", ms=4)
ax.annotate(r"$(\frac{3}{8},\frac{3}{8},\frac{3}{8})$", (0.75, 0.375), textcoords="offset points", xytext=(8, 4))
ax.set_xlabel(r"$a_1+a_2$  (section $a_1=a_2$)")
ax.set_ylabel(r"$a_3$")
ax.set_xlim(0, 1.15); ax.set_ylim(0, 1.15); ax.set_aspect("equal")
ax.legend(frameon=False, fontsize=7.5, loc="upper right")
ax.grid(alpha=0.25, lw=0.5)

ax = axes[1]
# radial stretch 1/D on the flat simplex: s(w) = (sum a) on the surface in direction of barycentric w
n = 220
xs, ys, cs = [], [], []
for i in range(1, n):
    for j in range(1, n - i):
        b = np.array([i / n, j / n, 1 - (i + j) / n])   # direction in the flat simplex
        scale = 1.0 / D(b)                               # point b*scale lies on {D = 1}
        xs.append(b[1] + b[2] / 2); ys.append(b[2] * math.sqrt(3) / 2); cs.append(scale)
sc = ax.scatter(xs, ys, c=cs, s=1.2, cmap="viridis", vmin=1.0, vmax=1.125, rasterized=True)
ax.plot([0, 1, 0.5, 0], [0, 0, math.sqrt(3) / 2, 0], color="k", lw=0.8)
ax.set_aspect("equal"); ax.axis("off")
cb = fig.colorbar(sc, ax=ax, fraction=0.046, pad=0.02)
cb.set_label(r"$a_1+a_2+a_3$ on $\{D=1\}$", fontsize=8)
ax.text(0.5, -0.09, "direction $a/(a_1+a_2+a_3)$", ha="center", fontsize=8)
fig.tight_layout()
fig.savefig(os.path.join(out, "fig_simplex.pdf"), dpi=300)
plt.close(fig)
print("figures written")
