#!/usr/bin/env python3
"""Draw the zero-coupling profile and the certified infinitesimal shifts.

The plot displays derivatives at zero, not finite-coupling approximations.
All numerical proof obligations are handled by certify_constants.py.
"""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
data = json.loads((ROOT / "data/constants_certificate.json").read_text())
intervals = data["intervals"]

def mid(name):
    item = intervals[name]
    return (float(item["lower"]) + float(item["upper"])) / 2

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": "#27333C", "text.color": "#27333C",
    "xtick.color": "#4B5962", "ytick.color": "#4B5962",
    "pdf.fonttype": 42, "ps.fonttype": 42,
})
fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.6, 4.0),
                            gridspec_kw={"width_ratios": [1.16, 1]})
v = np.linspace(.004, .5, 1000)
pb = (36*np.pi)**(1/3)*v**(2/3)
pc = 2*np.sqrt(np.pi*v)
ps = np.full_like(v, 2.)
v1, v2 = 4*np.pi/81, 1/np.pi
ax.plot(v, pb, color="#1D5962", lw=1.7, label="Ball")
ax.plot(v, pc, color="#C67C2E", lw=1.7, label="Circular tube")
ax.plot(v, ps, color="#435D8A", lw=1.7, label="Slab")
ax.plot(v, np.minimum(np.minimum(pb, pc), ps), color="#1F2930", lw=3.1,
        label="Global minimum", zorder=4)
for t, label in [(v1, r"$4\pi/81$"), (v2, r"$1/\pi$")]:
    ax.axvline(t, ls=(0, (3, 3)), lw=.9, color="#89959C")
    ax.text(t, .11, label, ha="center", va="bottom", fontsize=10,
            bbox={"fc":"white", "ec":"none", "pad":1})
ax.set(xlim=(0,.5), ylim=(0,3.3), xlabel="Occupied volume v",
       ylabel="Perimeter", title="A   Accepted profile at zero repulsion")
ax.legend(frameon=False, fontsize=8.7, loc="upper left")
ax.grid(axis="y", alpha=.16)

a1 = mid("ball_cylinder_volume_derivative")*1e7
a2 = mid("cylinder_slab_volume_derivative")*1e7
bx.axvline(0, color="#9AA4AA", lw=1)
for y, value, color in [(1,a1,"#1D5962"), (0,a2,"#435D8A")]:
    bx.annotate("", xy=(value,y), xytext=(0,y),
                arrowprops={"arrowstyle":"-|>","lw":2.3,"color":color,
                            "mutation_scale":15})
    bx.plot([value],[y],"o",color=color,markersize=5)
    bx.text(value, y+.19, f"{value:+.9f}",ha="center",color=color,fontsize=10)
bx.set_yticks([1,0], ["Ball to tube", "Tube to slab"])
bx.tick_params(axis="y",length=0,pad=7)
bx.set(xlim=(-2.8,4.5), ylim=(-.6,1.65),
       xlabel=r"Boundary derivative $10^7\,d v_*/d\varepsilon$",
       title="B   Certified direction of each transition")
bx.spines["left"].set_visible(False)
bx.text(.5,-.31,"Derivatives at zero; the tube interval contracts.",
        transform=bx.transAxes,ha="center",fontsize=9,color="#59666E")
fig.subplots_adjust(left=.065,right=.985,bottom=.22,top=.88,wspace=.47)
out=ROOT/"figures"
out.mkdir(exist_ok=True)
fig.savefig(out/"profile_and_shifts.pdf",bbox_inches="tight")
fig.savefig(out/"profile_and_shifts.png",dpi=190,bbox_inches="tight")
print("Created figures/profile_and_shifts.pdf and .png")
