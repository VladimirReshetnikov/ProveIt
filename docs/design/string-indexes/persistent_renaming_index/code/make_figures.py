#!/usr/bin/env python3
"""Regenerate the paper's two vector figures from explicit geometry and CSV data."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.labelcolor": "#23354b",
    "text.color": "#23354b",
    "axes.edgecolor": "#8794a4",
    "xtick.color": "#48586d",
    "ytick.color": "#48586d",
    "pdf.fonttype": 42,
})

# Example in Section 3: T = a b a c b a, query [2,6).
fig, ax = plt.subplots(figsize=(7.0, 3.25), layout="constrained")
ax.add_patch(Rectangle((2,2),4,2.6,facecolor="#d9eee8",edgecolor="none",zorder=0))
ax.axhline(2,color="#22816b",lw=1.1,ls="--")
ax.axvline(2,color="#22816b",lw=1.1,ls="--")
ax.axvline(6,color="#22816b",lw=1.1,ls="--")
ax.scatter([2,4],[0,1],s=85,c="#ad5b48",edgecolors="white",linewidths=1.2,zorder=3)
ax.scatter([5],[2],s=110,c="#15765d",edgecolors="white",linewidths=1.2,zorder=3)
ax.annotate("distance 2\nexcluded",(2,0),xytext=(2.25,.22),fontsize=9,color="#8b4638")
ax.annotate("distance 3\nexcluded",(4,1),xytext=(4.18,.53),fontsize=9,color="#8b4638")
ax.annotate("distance 3\nincluded",(5,2),xytext=(5.18,2.25),fontsize=9,color="#13644f")
ax.text(3.65,3.8,"Query rectangle",ha="center",weight="bold",color="#13644f")
ax.text(3.65,3.32,r"$2\leq i<6,\quad p(i)\geq 2$",ha="center",color="#13644f")
ax.set(xlim=(-.15,6.45),ylim=(-.45,4.6),xlabel=r"Occurrence position $i$",
       ylabel=r"Predecessor position $p(i)$",xticks=range(7),yticks=range(5))
ax.grid(axis="y",color="#e6e9ee",lw=.5,zorder=-2)
fig.savefig(OUT / "predecessor_rectangle.pdf")
fig.savefig(OUT / "predecessor_rectangle.png",dpi=180)
plt.close(fig)

with (ROOT / "code" / "scaling_results.csv").open(newline="") as f:
    rows=list(csv.DictReader(f))
x=[int(r["log2_n"])**2 for r in rows]
alloc=[int(r["update_nodes_max"]) for r in rows]
visits=[int(r["query_visits_max"]) for r in rows]
fig, axes=plt.subplots(1,2,figsize=(8.5,3.0),layout="constrained")
for ax,values,color,title,ylabel in (
    (axes[0],alloc,"#22658a","Substitution","Maximum allocated nodes"),
    (axes[1],visits,"#15765d","Window fingerprint","Maximum visited nodes"),
):
    ax.plot(x,values,"o-",color=color,lw=1.8,markersize=5)
    ax.set(xlabel=r"$(\log_2 n)^2$",ylabel=ylabel,title=title,
           xticks=x)
    ax.set_ylim(0,max(values)*1.18)
    ax.grid(color="#e6e9ee",lw=.6)
    for xi,yi in zip(x,values):
        ax.annotate(str(yi),(xi,yi),xytext=(0,7),textcoords="offset points",
                    ha="center",fontsize=8,color=color)
fig.savefig(OUT / "structural_work.pdf")
fig.savefig(OUT / "structural_work.png",dpi=180)
plt.close(fig)
print("Regenerated figures/predecessor_rectangle.pdf and figures/structural_work.pdf")

