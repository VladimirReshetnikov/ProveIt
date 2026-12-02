#!/usr/bin/env python3
"""Reproducible figure from the proved formulas, not empirical simulation."""
from math import prod
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
P = prod(1-2.**(-j) for j in range(1,201))
E = prod(1-2.**(-2*j) for j in range(1,101))
C = P/E
delta = C*P
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                     'axes.spines.top':False,'axes.spines.right':False,
                     'savefig.bbox':'tight','pdf.fonttype':42})
fig, axes = plt.subplots(1,2,figsize=(10.8,3.7),gridspec_kw={'width_ratios':[1.35,1]})
for parity,color,marker,label in [(0,'#1F5D92','o','Even degree exponent'),
                                  (1,'#BA5624','D','Odd degree exponent')]:
    xs=[0.]; ys=[(1+(2*parity-1)*delta)/2]
    for s in range(parity,6,2):
        point=2.**(s/2)
        mass=C*2.**(-s*(s+1)/2)/prod(1-2.**(-j) for j in range(1,s+1))/2
        xs += [-point,point]; ys += [mass,mass]
    order=np.argsort(xs); xs=np.array(xs)[order]; ys=np.array(ys)[order]
    # Keep the two distinct masses at zero visibly separated by marker only.
    axes[0].vlines(xs,0,ys,color=color,alpha=.70,lw=1.8)
    axes[0].scatter(xs,ys,s=32,color=color,marker=marker,label=label,zorder=3)
axes[0].set(xlabel='Normalized signed rank deficit',ylabel='Probability mass',
            title='Different discrete laws',xlim=(-6,6),ylim=(0,.61))
axes[0].legend(frameon=False,loc='upper left',fontsize=8.7)
axes[0].grid(axis='y',alpha=.16)
orders=list(range(2,17,2))
rankmom=[prod(1+2**i for i in range(1,m)) for m in range(1,9)]
gauss=[prod(range(1,2*m,2)) for m in range(1,9)]
axes[1].semilogy(orders,rankmom,'o-',color='#1F5D92',label='Either rank limit',lw=1.8)
axes[1].semilogy(orders,gauss,'s--',color='#64735C',label='Standard Gaussian',lw=1.5)
axes[1].set(xlabel='Moment order',ylabel='Even moment (log scale)',
            title='One common moment sequence',xticks=orders)
axes[1].legend(frameon=False,fontsize=8.7)
axes[1].grid(alpha=.16)
fig.tight_layout(w_pad=2.8)
fig.savefig(ROOT/'figures'/'two_laws.pdf')
fig.savefig(ROOT/'figures'/'two_laws.png',dpi=170)
print(ROOT/'figures'/'two_laws.pdf')
