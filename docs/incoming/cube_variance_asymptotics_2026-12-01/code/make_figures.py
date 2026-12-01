"""Create the manuscript's scientific figure from its explicit formulas."""
from pathlib import Path
import json
import math
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parents[1]
cert=json.loads((ROOT/'data'/'algebra_certificate.json').read_text())
r=float(cert['r']['lower_decimal'])
x=math.sqrt(r)
t=-2*x/(3*(1+r))
nodes=np.array([(-1-x)/2,(t-x)/2,(1-x)/2])
weights=np.array([math.prod(nodes)/(u*u*math.prod(u-v for v in nodes if v!=u))
                  for u in nodes])
plt.rcParams.update({'font.family':'DejaVu Serif','font.size':9,
                     'mathtext.fontset':'cm','axes.spines.top':False,
                     'axes.spines.right':False,'axes.labelcolor':'#173f50',
                     'text.color':'#173f50','axes.titleweight':'normal'})
fig,axs=plt.subplots(1,2,figsize=(6.65,3.0),gridspec_kw={'wspace':0.36})
y=np.linspace(-1,1,900)
q=1-2*(1-y*y)*(1-3*t*t+2*t*y)/(1-t*t)**2
ax=axs[0]
ax.axhline(0,color='#94a3a8',lw=.7)
ax.axhline(1,color='#ccd6da',lw=.7,ls='--')
ax.axhline(-1,color='#ccd6da',lw=.7,ls='--')
ax.plot(y,q,color='#176176',lw=1.8)
ax.scatter([-1,t,1],[1,-1,1],color='#176176',s=20,zorder=4)
ax.scatter([x],[0],color='#b05332',s=25,zorder=5)
ax.annotate(r'$x_*\simeq0.470626$',(x,0),xytext=(-72,17),
            textcoords='offset points',color='#b05332',fontsize=8,
            arrowprops={'arrowstyle':'-','color':'#b05332','lw':.6})
ax.set(xlim=(-1.06,1.06),ylim=(-1.2,1.25),xlabel=r'$y$',ylabel=r'$Q_{t_*}(y)$',
       title='Exact cubic extremizer')
ax.set_xticks([-1,0,1]); ax.set_yticks([-1,0,1])

ax=axs[1]
ax.axhline(0,color='#94a3a8',lw=.7)
for u,w in zip(nodes,weights):
    color='#176176' if w>0 else '#b05332'
    ax.plot([u,u],[0,w],color=color,lw=2)
    ax.scatter([u],[w],s=24,color=color,zorder=4)
    ax.annotate(f'{w:+.4f}',(u,w),xytext=(0,7 if w>0 else -15),
                textcoords='offset points',ha='center',fontsize=8,color=color)
ax.axvline(0,color='#d2dadd',lw=.7,ls=':')
ax.set(xlim=(-.84,.36),ylim=(-3.12,2.1),xlabel=r'$t_i$',ylabel=r'$v_i$',
       title='Optimal signed interpolation')
ax.set_xticks([nodes[0],nodes[1],0,nodes[2]])
ax.set_xticklabels(['−0.7353','−0.3637','0','0.2647'],fontsize=7.5)
ax.text(.96,.20,r'$\sum |v_i|=\Lambda_3$',transform=ax.transAxes,ha='right',fontsize=9)
fig.subplots_adjust(bottom=.21,top=.85,left=.09,right=.99)
(ROOT/'figures').mkdir(exist_ok=True)
fig.savefig(ROOT/'figures'/'cubic_extremizer.pdf',bbox_inches='tight')
fig.savefig(ROOT/'figures'/'cubic_extremizer.png',dpi=220,bbox_inches='tight')
print('Created cubic_extremizer.pdf and cubic_extremizer.png')
