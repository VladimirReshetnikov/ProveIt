"""Regenerate the worked example figure using Python and Matplotlib."""
from pathlib import Path
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator

levels = [-3, -1, 2, -2, 1, 4]
balances = [levels[i] - levels[i-1] for i in range(6)]

def cost(t):
    shifted = [a + (t if i < 3 else 0) for i, a in enumerate(levels)]
    cut = sorted(shifted)[2]
    return sum(abs(z-cut) for z in shifted)

fig, (network, profile) = plt.subplots(1, 2, figsize=(8.3, 2.6), gridspec_kw={"width_ratios":[1,1.6]})
ink, teal, muted = "#162d39", "#00776f", "#546a76"
pts = [(math.cos(math.pi-i*math.pi/3), math.sin(math.pi-i*math.pi/3)) for i in range(6)]
for i, (x,y) in enumerate(pts):
    nx,ny = pts[(i+1)%6]
    network.plot([x,nx], [y,ny], color=teal if i<3 else "#8ca3aa", lw=2.2)
for i,(x,y) in enumerate(pts):
    network.scatter(x,y,s=185,color=ink,zorder=3)
    network.text(x,y,str(i),ha="center",va="center",color="white",size=8,zorder=4)
    network.text(1.32*x,1.3*y,format(balances[i],"+d"),ha="center",va="center",color=muted,fontsize=9)
network.set(xlim=(-1.58,1.58),ylim=(-1.42,1.42),aspect="equal")
network.set_title("Unit-length ring",loc="left",fontsize=11,fontweight="semibold",color=ink)
network.axis("off")
knots=[-6,-4,2,7,10]
profile.plot(knots,[cost(t) for t in knots],color=teal,lw=2.8)
profile.scatter([0,2],[cost(0),cost(2)],color=ink,zorder=4,s=25)
profile.annotate("(0, 13)",(0,13),(-2,28),textcoords="offset points", ha="center",size=8,arrowprops=dict(arrowstyle="-",color=muted))
profile.annotate("(2, 11)",(2,11),(15,4),textcoords="offset points",ha="left",size=8)
profile.set(xlim=(-6.3,10.3),ylim=(9,28),xlabel="Transfer amount  t",ylabel="Optimal cost")
profile.xaxis.set_major_locator(MultipleLocator(2))
profile.yaxis.set_major_locator(MultipleLocator(4))
profile.grid(axis="y",color="#dae0e1",lw=.7)
profile.spines[["right","top"]].set_visible(False)
profile.tick_params(labelsize=8)
profile.set_title("Add t at vertex 0 and subtract t at vertex 3",loc="left",fontsize=10,fontweight="semibold",color=ink)
fig.tight_layout()
fig.savefig(Path(__file__).with_name("ring_profile.pdf"),bbox_inches="tight")
