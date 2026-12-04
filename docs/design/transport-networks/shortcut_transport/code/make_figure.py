"""Regenerate paper/example.pdf. Requires matplotlib only for this figure."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

navy, teal = "#19384a", "#007c76"
fig, (a, b) = plt.subplots(1, 2, figsize=(8.2, 2.65), gridspec_kw={"width_ratios": [1.25, 1]})
a.plot(range(4), [0]*4, color=navy, lw=2)
a.scatter(range(4), [0]*4, color=navy, s=35)
for i, (balance, name) in enumerate(zip((-4, 3, -1, 2), ("root", "1", "2", "3"))):
    a.text(i, -.21, f"{name}\n{balance:+d}", ha="center", va="top", color=navy, fontsize=10)
for i, (w, f) in enumerate(((3,4), (2,1), (1,2))):
    a.text(i+.5, .12, f"{w}, {f}", ha="center", color=navy, fontsize=10)
a.annotate("", (-.02,.07), (3.02,.07), arrowprops={"arrowstyle": "->", "connectionstyle":"arc3,rad=.39", "color":teal,"lw":1.8})
a.text(1.5,.74,"proposed link, tariff c",ha="center",color=teal,fontsize=10)
a.set(xlim=(-.25,3.25),ylim=(-.78,1.04))
a.axis("off")
b.plot([0,2,6,7],[8,12,16,16],color=teal,lw=2.5)
b.scatter([0,2,6],[8,12,16],color=teal,s=20,zorder=3)
b.axhline(16,color=navy,lw=.8,ls=":",alpha=.6)
b.set(xlim=(-.2,7.2),ylim=(7,17),xticks=[0,2,4,6],yticks=[8,12,16],xlabel="Price per unit on the new link",ylabel="Minimum cost")
b.spines[["right","top"]].set_visible(False)
b.tick_params(colors=navy)
b.grid(axis="y",alpha=.14)
fig.tight_layout(w_pad=2.2)
fig.savefig(Path(__file__).resolve().parents[1]/"paper"/"example.pdf",bbox_inches="tight",pad_inches=.04)
