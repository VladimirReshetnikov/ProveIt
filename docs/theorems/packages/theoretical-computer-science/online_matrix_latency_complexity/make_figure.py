#!/usr/bin/env python3
"""Generate figure and sample CSV using the explicit conditional formula."""
from pathlib import Path
import csv
import numpy as np
import matplotlib.pyplot as plt

def gamma(u,v,b):
    u,v=max(u,v),min(u,v)
    if b<=u*v/(u+v): return u+v-b
    if u>v and b>=u*v/(u-v): return u
    return u+(u*v-(u-v)*b)**2/(4*u*v*b)

here=Path(__file__).resolve().parent
bs=np.linspace(0,2.5,501)
shapes=[(1,1),(1,.75),(1,.5)]
fig,ax=plt.subplots(figsize=(6.4,3.4),layout='constrained')
for (u,v),style in zip(shapes,['-','--','-.']):
    ax.plot(bs,[gamma(u,v,b) for b in bs],style,label=fr'$u={u:g},\ v={v:g}$',linewidth=2)
ax.axhline(1,color='0.45',linewidth=.9,linestyle=':',label='input-size exponent')
ax.set(xlabel=r'Latency exponent $\beta$',ylabel=r'Work per query exponent $\gamma$',xlim=(0,2.5),ylim=(.96,2.04))
ax.grid(alpha=.18);ax.legend(frameon=False,loc='upper right',fontsize=9)
fig.savefig(here/'latency_curves.pdf'); plt.close(fig)
with open(here/'exponent_samples.csv','w',newline='') as f:
    w=csv.writer(f);w.writerow(['beta','square_1_1','rectangular_1_0.75','rectangular_1_0.5'])
    for b in bs: w.writerow([f'{b:.4f}']+[f'{gamma(u,v,b):.12g}' for u,v in shapes])
