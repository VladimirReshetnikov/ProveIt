"""Plot the proved asymptotic classification, not empirical running times."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})
fig, ax = plt.subplots(figsize=(7.2, 5.4), constrained_layout=True)
a = np.linspace(0, 1.5, 500)
ax.fill_between(a, 0, a + .5, color="#d9e9f3")
ax.fill_between(a, a + .5, a + 1, color="#fff0cd")
ax.fill_between(a, a + 1, 2.6, color="#e0eee3")
ax.plot(a, a + .5, color="#27617d", lw=1.7)
ax.plot(a, a + 1, color="#426b4b", lw=1.7, ls="--")
ax.text(.90, .48, "Polynomial query growth\n" +
        r"$Q=d^{\,1+2a-2b+o(1)}$", ha="center", va="center",
        color="#18364b", fontsize=12)
ax.text(.84, 1.60, "Exactly one query", ha="center", va="center",
        rotation=32, color="#7b540e", fontsize=11)
ax.text(.45, 1.98, "Zero queries", ha="center", va="center",
        color="#36583e", fontsize=12)
ax.annotate(r"$b=a+\frac{1}{2}$: bounded queries", xy=(.34,.84),
            xytext=(.05,.45), color="#27617d", fontsize=9,
            arrowprops={"arrowstyle": "-", "color": "#27617d"})
ax.annotate(r"$b=a+1$: exact threshold in the paper", xy=(1.14,2.14),
            xytext=(.51,2.45), color="#426b4b", fontsize=9,
            arrowprops={"arrowstyle": "-", "color": "#426b4b"})
ax.set_xlim(0,1.5)
ax.set_ylim(0,2.6)
ax.set_xticks(np.arange(0,1.51,.25))
ax.set_yticks(np.arange(0,2.51,.5))
ax.set_xlabel(r"Accuracy exponent $a$  ($\varepsilon=\varepsilon_0 d^{-a}$)")
ax.set_ylabel(r"Curvature decay exponent $b$  ($\beta=d^{-b}$)")
ax.set_title("Optimal query complexity as the target approaches a Gaussian",
             loc="left", color="#18364b", fontsize=12, pad=14)
ax.grid(alpha=.18, lw=.6)
ax.set_axisbelow(True)
for ext in ("pdf", "png", "svg"):
    fig.savefig(OUT / f"phase_diagram.{ext}", dpi=200)
plt.close(fig)
print("Wrote phase_diagram.pdf, .png, and .svg")
