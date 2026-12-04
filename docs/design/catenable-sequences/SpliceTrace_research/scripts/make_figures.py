#!/usr/bin/env python3
"""Optional plot regeneration; data-structure code has no plotting dependency."""
from pathlib import Path
import json
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator

ROOT=Path(__file__).resolve().parents[1]
FIG=ROOT/"figures"
FIG.mkdir(exist_ok=True)
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,
                     "axes.spines.top":False,"axes.spines.right":False,
                     "axes.labelcolor":"#173446","text.color":"#173446",
                     "axes.edgecolor":"#B1BDC3","grid.alpha":0.2,
                     "pdf.fonttype":42,"ps.fonttype":42})

fig,ax=plt.subplots(figsize=(7.7,3.6))
parts=[(0,[0]),(1,[4,3,2]),(4,[8,9]),(6,[1]),(7,[7,6,5]),(10,[10,11])]
colors=["#136F75","#D57934","#2C7FB0","#9072AD","#CB5857","#547B45"]
for (start,values),color in zip(parts,colors):
    positions=list(range(start,start+len(values)))
    ax.plot(positions,values,"o-",color=color,lw=2.7,ms=6,zorder=3)
    ax.axvspan(start-.45,start+len(values)-.55,color=color,alpha=.055,zorder=1)
ax.plot([0,11],[0,11],"--",color="#B5BEC4",lw=1,label="unchanged position")
ax.set(xlabel="Position in target version B",ylabel="Position in source version A",
       xlim=(-.5,11.5),ylim=(-.5,11.5))
ax.set_xticks(range(12)); ax.set_yticks(range(0,12,2))
ax.grid(True); ax.legend(frameon=False,loc="upper left",fontsize=9)
fig.tight_layout()
fig.savefig(FIG/"relative_order.pdf",bbox_inches="tight")
fig.savefig(FIG/"relative_order.png",dpi=180,bbox_inches="tight")
plt.close(fig)

data=json.loads((ROOT/"results"/"experiments.json").read_text())
growth=data["path_growth"];timing=data["explicit_comparison"]
fig,(a,b)=plt.subplots(1,2,figsize=(9,3.6))
k=[x["k"] for x in growth]
nodes=[x["nodes_created"] for x in growth]
runs=[x["runs"] for x in growth]
a.loglog(k,nodes,"o-",color="#136F75",label="compiler allocations")
a.loglog(k,runs,"s-",color="#D57934",label="relative runs")
factor=nodes[-1]/((k[-1]+1)*math.log2(k[-1]+2))
a.loglog(k,[factor*(v+1)*math.log2(v+2) for v in k],"--",color="#8D9AA1",
         label="scaled (k + 1) log₂(k + 2)")
a.set(xlabel="Recorded path length k",ylabel="Count",title="Path-size scaling")
a.grid(True,which="both");a.legend(fontsize=8,frameon=False,loc="upper left")
n=[x["n"] for x in timing]
b.loglog(n,[1000*x["compact_seconds"] for x in timing],"o-",color="#136F75",label="compact pair index")
b.loglog(n,[1000*x["explicit_seconds"] for x in timing],"s-",color="#D57934",label="explicit baseline")
b.set(xlabel="Number of records n",ylabel="Median time (ms)",title="Fixed 32-edit comparison")
b.grid(True,which="both");b.legend(fontsize=8,frameon=False,loc="upper left")
fig.tight_layout(w_pad=2)
fig.savefig(FIG/"scaling.pdf",bbox_inches="tight")
fig.savefig(FIG/"scaling.png",dpi=180,bbox_inches="tight")
plt.close(fig)
print("Generated relative_order.pdf and scaling.pdf")
