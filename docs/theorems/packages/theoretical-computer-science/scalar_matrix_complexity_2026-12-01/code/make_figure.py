"""Plot the proved exponent law (not measured running times)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False})
b = np.linspace(0, 1, 301)
fig, ax = plt.subplots(figsize=(7.2, 3.7), layout="constrained")
ax.plot(b, 1+2*b, color="#8797A8", ls="--", lw=2, label="Scalar band elimination: 1 + 2 beta")
ax.plot(b, 1+1.25*b, color="#174F69", lw=2.8, label="Optimal exact exponent: 1 + 5 beta / 4")
ax.plot(b, 1+b, color="#AD6E33", ls=":", lw=2.2, label="Number of input entries: 1 + beta")
ax.fill_between(b, 1+b, 1+1.25*b, color="#174F69", alpha=.08)
ax.set(xlim=(0, 1), ylim=(.98, 3.05), xlabel=r"Bandwidth exponent $\beta$ in $b=n^\beta$",
       ylabel="Exponent of n", xticks=np.linspace(0, 1, 5), yticks=[1,1.5,2,2.25,2.5,3])
ax.grid(alpha=.17)
ax.legend(loc="upper left", fontsize=9, frameon=False)
fig.savefig(root/"figures"/"bandwidth_exponents.pdf")
fig.savefig(root/"figures"/"bandwidth_exponents.png", dpi=180)
plt.close(fig)
