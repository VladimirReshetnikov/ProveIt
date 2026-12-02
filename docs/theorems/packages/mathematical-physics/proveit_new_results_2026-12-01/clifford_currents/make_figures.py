#!/usr/bin/env python3
"""Regenerate the manuscript's exact-formula shell plots."""
from pathlib import Path
import itertools
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parent

def radii(d,R):
    return np.sqrt(sorted({sum(t*t for t in k) for k in itertools.product(range(-R,R+1),repeat=d)
                          if sum(t*t for t in k)<=R*R}))

plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.spines.top':False,
                     'axes.spines.right':False,'pdf.fonttype':42})
r=np.linspace(0,5,1601)
fig,axs=plt.subplots(1,2,figsize=(9.1,3.4),layout='constrained')
for d,color in ((2,'#183857'),(3,'#bf602e')):
    nodes=radii(d,6)
    vals=np.interp(r,nodes,nodes*nodes)
    axs[0].plot(r,vals,label=f'd = {d}',color=color,lw=1.9)
    axs[1].plot(r,vals-r*r,label=f'd = {d}',color=color,lw=1.6)
axs[0].plot(r,r*r,color='#6a7681',ls='--',lw=1,label=r'$r^2$')
axs[0].plot(r,r*r/3,color='#607c69',ls=':',lw=1.7,label=r'local cost, $d=3$')
axs[0].set(title='Exact dilute isotropic energy',xlabel=r'$r=d|a|$',ylabel=r'$\mathcal{F}/(m\rho)$')
axs[1].set(title='Exact lattice correction',xlabel=r'$r=d|a|$',ylabel=r'$\Phi_d(r)-r^2$',ylim=(-.008,.27))
for ax in axs:
    ax.legend(frameon=False,fontsize=8)
    ax.grid(alpha=.18)
(ROOT/'figures').mkdir(exist_ok=True)
fig.savefig(ROOT/'figures'/'shell_law.pdf',bbox_inches='tight')
fig.savefig(ROOT/'figures'/'shell_law.png',dpi=180,bbox_inches='tight')
