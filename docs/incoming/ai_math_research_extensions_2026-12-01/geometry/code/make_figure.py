"""Illustrate an exact theorem; floating-point plots are not proof certificates."""
from pathlib import Path
import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 50
M = 4800
out = Path(__file__).resolve().parents[1] / "figures"
out.mkdir(parents=True, exist_ok=True)

def radius(theta):
    c = mp.cos(theta)
    def f(r):
        return 2 * M**2 * (r**8 - 1) - (1 - r*c)**8
    # The rigorous monotonicity and localization are established in the paper.
    lo, hi = mp.mpf(1), mp.mpf(1) + mp.mpf(32) / M**2
    for _ in range(170):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2

theta = np.linspace(0, 2*np.pi, 721)
r = np.array([float(radius(mp.mpf(str(t)))) for t in theta])
t = np.linspace(0, np.pi, 241)
excess = np.array([float((radius(mp.mpf(str(v)))-1)*10**7) for v in t])

plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10,
                     "axes.spines.top":False, "axes.spines.right":False,
                     "savefig.bbox":"tight"})
fig, ax = plt.subplots(1, 2, figsize=(9.2, 3.8), gridspec_kw={"width_ratios":[1,1.35]})
ax[0].fill(r*np.sin(theta), r*np.cos(theta), color="#e5f0f2")
ax[0].plot(r*np.sin(theta), r*np.cos(theta), color="#176472", linewidth=1.7)
ax[0].scatter([0],[1],s=40,color="#b84a39",zorder=5)
ax[0].annotate(r"$N=(0,0,1)$",(0,1),xytext=(.13,1.12),color="#963e32",fontsize=10)
ax[0].set(xlim=(-1.25,1.25),ylim=(-1.2,1.32),xlabel=r"$x$",ylabel=r"$z$",
          title="Meridian section: visually round")
ax[0].set_aspect("equal")
ax[0].set_xticks([-1,0,1]); ax[0].set_yticks([-1,0,1])
ax[1].plot(t*180/np.pi,excess,color="#176472",linewidth=2)
ax[1].set(xlabel="Polar angle from the north pole (degrees)",
          ylabel=r"Radial excess $10^7(\rho-1)$",xlim=(0,180),
          title="Small deformation, exact arithmetic restriction")
ax[1].set_xticks([0,45,90,135,180]); ax[1].grid(alpha=.17)
fig.suptitle(r"$2M^2((x^2+y^2+z^2)^4-1)-(1-z)^8=0,\quad M=4800$",fontsize=12,y=1.04)
fig.tight_layout(w_pad=2.0)
for ext in ("pdf","png","svg"):
    fig.savefig(out / ("unique_rational_point."+ext),dpi=180)
print("Created figure for M=4800. Maximum plotted radial excess:",float(excess.max())/10**7)
