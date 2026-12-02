#!/usr/bin/env python3
"""Generate exact-formula illustrations; no empirical theorem is inferred."""
from pathlib import Path
import csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
FIGURES = ROOT / "figures"
FIGURES.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#23313f", "text.color": "#23313f",
    "axes.edgecolor": "#7d8996", "xtick.color": "#52606d",
    "ytick.color": "#52606d", "pdf.fonttype": 42,
})

fig, axes = plt.subplots(1, 2, figsize=(10.3, 3.65), constrained_layout=True)
x = np.linspace(0, 1.7, 400)
kappa = 4.0
r = np.sqrt(1 + 4*kappa)
alpha = x/r
ratio = 1 + (1-alpha*r)/(kappa*(1+alpha/r))
axes[0].axvspan(0, 1, color="#e5f3f0")
axes[0].plot(x, ratio, color="#006e66", linewidth=2.3)
axes[0].axhline(1, color="#909ca8", linewidth=1)
axes[0].axvline(1, color="#cf6b44", linestyle="--", linewidth=1.2)
axes[0].scatter([1], [1], color="#cf6b44", zorder=5, s=35)
axes[0].set(xlim=(0,1.7), xlabel=r"Relative error / sharp radius: $\alpha/\rho_\kappa$",
            ylabel=r"Competing shear score / true score",
            title=r"Exact boundary witness ($\kappa=4$)")
axes[0].text(.12, 1.025, "True basis wins", fontsize=9, color="#006e66")
axes[0].text(1.08, .91, "Shear wins", fontsize=9, color="#a34e2e")

ns = np.geomspace(2, 1e4, 250)
delta = .05
kap = 4
old = 2048*ns**2*kap**2*(ns*np.log(9)+np.log(2/delta))
new = np.maximum(128*(ns*np.log(9)+np.log(4/delta)),
                 14*kap*np.log(16*ns**2/delta))
lower = (ns+kap*np.log(ns/delta))/6
axes[1].loglog(ns, old, color="#8a96a5", linewidth=1.8, label="Pinned paper: sufficient")
axes[1].loglog(ns, new, color="#006e66", linewidth=2.3, label="This paper: sufficient")
axes[1].loglog(ns, lower, color="#cf6b44", linewidth=1.7, linestyle="--", label="This paper: necessary")
axes[1].set(xlabel="Dimension n", ylabel="Number of observations",
            title=r"Proved bounds ($\kappa=4$, $\delta=0.05$)")
axes[1].legend(frameon=False, fontsize=8, loc="upper left")
for ax in axes:
    ax.grid(axis="y", alpha=.15)
fig.savefig(FIGURES / "sharpness_and_samples.pdf")
fig.savefig(FIGURES / "sharpness_and_samples.png", dpi=180)
plt.close(fig)

with (ROOT / "verification" / "sample_bounds.csv").open("w", newline="") as f:
    writer=csv.writer(f)
    writer.writerow(["n","kappa","delta","old_sufficient","new_sufficient","necessary_lower"])
    for n in [2,10,100,1000,10000]:
        o=2048*n*n*kap*kap*(n*np.log(9)+np.log(2/delta))
        u=max(128*(n*np.log(9)+np.log(4/delta)),14*kap*np.log(16*n*n/delta))
        l=(n+kap*np.log(n/delta))/6
        writer.writerow([n,kap,delta,int(np.ceil(o)),int(np.ceil(u)),float(l)])
print("Created formula-based figures and sample_bounds.csv")
