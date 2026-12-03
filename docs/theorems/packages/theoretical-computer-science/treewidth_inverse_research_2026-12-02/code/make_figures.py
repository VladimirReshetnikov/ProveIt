#!/usr/bin/env python3
"""Regenerate the theoretical phase and graph-schematic figures."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
OUT = Path(__file__).resolve().parents[1] / 'figures'
OUT.mkdir(exist_ok=True)
plt.rcParams.update({'font.size': 10, 'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})
a=np.linspace(0,1,1001)
f=np.full_like(a,2.0); mask=a>.5; f[mask]=1+a[mask]+1/(4*a[mask])
g=1+1.25*a
fig,ax=plt.subplots(figsize=(7,3.5),layout='constrained')
ax.axvspan(0,.5,color='#e6f4ef',zorder=0)
ax.plot(a,f,color='#086c70',lw=2.5,label='Full inverse / all-pairs resistance')
ax.plot(a,g,color='#475569',lw=2,ls='--',label='Determinant / selected statistics')
ax.axvline(.5,color='#086c70',lw=1,ls=':')
ax.scatter([.5,1],[2,2.25],s=23,color='#086c70',zorder=4)
ax.text(.25,2.037,'Quadratic full-output regime',ha='center',color='#086c70',fontsize=9)
ax.set(xlabel=r'Treewidth exponent $\alpha=\log_n k$',ylabel='Optimal arithmetic exponent',xlim=(0,1),ylim=(.98,2.3),xticks=[0,.25,.5,.75,1],yticks=[1,1.25,1.5,1.75,2,2.25])
ax.legend(loc='lower right',frameon=False,fontsize=9)
ax.grid(axis='y',color='#d6dce1',lw=.6); ax.spines[['top','right']].set_visible(False)
fig.savefig(OUT/'phase.pdf'); fig.savefig(OUT/'phase.png',dpi=180); plt.close(fig)
fig,ax=plt.subplots(figsize=(7.4,3.1),layout='constrained'); ax.set_xlim(0,10);ax.set_ylim(0,4.25);ax.axis('off')
for cx,w,name,detail in [(1.6,2.3,r'$U$',r'$d$ pairs / $2d$ vertices'),(5,2.3,r'$V$',r'$b$ pairs / $2b$ vertices'),(8.4,2.3,r'$W$',r'$d$ pairs / $2d$ vertices')]:
    rect=FancyBboxPatch((cx-w/2,1.05),w,1.8,boxstyle='round,pad=0.05,rounding_size=.12',ec='#086c70' if name=='$V$' else '#475569',fc='#e6f4ef' if name=='$V$' else '#f1f5f9',lw=1.4)
    ax.add_patch(rect);ax.text(cx,2.53,name,ha='center',va='center',fontsize=15,fontweight='bold');ax.text(cx,2.12,detail,ha='center',fontsize=8.5)
    for dx in [-.36,.36]:
        ax.scatter([cx+dx,cx+dx],[1.70,1.34],s=25,facecolor='white',edgecolor='#475569',zorder=3)
        ax.text(cx+dx+.10,1.7,'+',fontsize=8,va='center');ax.text(cx+dx+.10,1.34,'−',fontsize=8,va='center')
for x0,x1,s in [(2.77,3.83,r'$tXD_V$'),(6.17,7.23,r'$uY$')]:
    ax.add_patch(FancyArrowPatch((x0,1.95),(x1,1.95),arrowstyle='<->',mutation_scale=11,lw=1.6,color='#086c70'))
    ax.text((x0+x1)/2,2.20,s,ha='center',fontsize=10,color='#086c70')
    ax.text((x0+x1)/2,1.50,'all edges',ha='center',fontsize=8,color='#475569')
ax.text(5,.70,r'Central bag: all $2b$ vertices of $V$',ha='center',fontsize=9,color='#086c70')
ax.text(5,.28,r'Pathwidth $\leq 2b$; no low-rank assumption on the full Laplacian',ha='center',fontsize=9,color='#475569')
ax.scatter([5],[3.80],s=55,facecolor='white',edgecolor='#475569',lw=1.3)
ax.plot([5,4.74],[3.7,2.9],color='#475569',lw=1);ax.plot([5,5.26],[3.7,2.9],color='#475569',lw=1)
ax.text(5.25,3.82,'extra vertex (one is the root)',va='center',fontsize=9)
ax.text(5,3.30,'equal weights to first pair',ha='center',fontsize=8,color='#475569')
fig.savefig(OUT/'gadget.pdf');fig.savefig(OUT/'gadget.png',dpi=180);plt.close(fig)
print('Wrote phase and gadget PDF/PNG figures.')
