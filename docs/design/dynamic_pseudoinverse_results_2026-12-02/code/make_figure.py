#!/usr/bin/env python3
"""Plot the proved exponent ledger, not empirical running-time measurements."""
from pathlib import Path
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
rho = 1.30991314372287429287
a = 0.50323551463996224838
h1 = (1 + math.sqrt(3)) / 4

def exponent(h):
    if h <= a:
        return rho
    if h <= h1:
        return (1 + h + math.sqrt((1-h)**2+1)) / 2
    return 2*h

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42, "ps.fonttype": 42})
fig, ax = plt.subplots(figsize=(7.3, 4.2), layout="constrained")
xs = [i/1000 for i in range(1001)]
ax.axvspan(0, a, color="#d9edf0", alpha=.8, zorder=0)
ax.plot(xs, [exponent(h) for h in xs], color="#155e75", lw=2.6)
ax.plot([a, h1], [rho, 2*h1], "o", color="#155e75", ms=5)
ax.axvline(.5, color="#8e9ba5", lw=.9, ls="--")
ax.annotate("No extra exponent\n" + r"for nullity up to $n^{0.503235\ldots}$",
            (.22, 1.325), xytext=(.22, 1.55), ha="center", color="#164e63",
            arrowprops={"arrowstyle": "-", "color": "#7b9ea8"})
ax.annotate("Curved transition", (.61, exponent(.61)), xytext=(.63, 1.18),
            ha="center", color="#3c4a57",
            arrowprops={"arrowstyle": "-", "color": "#8596a3"})
ax.text(.84, 1.87, "$R(h)=2h$", color="#155e75", rotation=38)
ax.text(.01, rho-.065, r"$\rho=1.309913\ldots$", color="#155e75")
ax.set(xlim=(0,1), ylim=(1.1,2.06),
       xlabel="Nullity exponent $h$   (kernel dimension $O(n^h)$)",
       ylabel="Worst-case update / entry-query exponent $R(h)$")
ax.set_xticks([0,.25,.5,.75,1])
ax.set_yticks([1.25,1.5,1.75,2])
ax.grid(axis="y", color="#e2e8ee", lw=.7)
out = ROOT / "figures"
out.mkdir(exist_ok=True)
fig.savefig(out / "nullity_tradeoff.pdf", metadata={"Title": "Dynamic pseudoinverse nullity tradeoff"})
fig.savefig(out / "nullity_tradeoff.png", dpi=180)
print(out / "nullity_tradeoff.pdf")
