#!/usr/bin/env python3
"""Generate publication figures from theorem formulas, not simulated posteriors."""
from pathlib import Path
import csv
import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.special import gammainc, gammaln
from scipy.stats import gamma

ROOT=Path(__file__).resolve().parents[1]
(ROOT/'figures').mkdir(exist_ok=True)
(ROOT/'tables').mkdir(exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,
                    'axes.spines.right':False,'pdf.fonttype':42,'ps.fonttype':42})
fig,axs=plt.subplots(1,2,figsize=(10.4,3.8),constrained_layout=True)
colors=['#195d75','#b24634','#72518a','#3d8157']
x=np.linspace(0,3.5,700)
for theta,color in zip((0.1,0.5,1,3),colors):
    axs[0].plot(x,gammainc(theta,x*x),color=color,lw=2,label=rf'$\theta={theta:g}$')
axs[0].set(xlabel=r'Scaled information $y=\sqrt{G_\theta}$',ylabel='Cumulative probability',ylim=(0,1.02),xlim=(0,3.5))
axs[0].legend(frameon=False,loc='lower right')
axs[0].grid(alpha=.16)
theta=np.geomspace(.005,30,800)
ratio=np.exp(gammaln(theta+.5)-gammaln(theta)-.5*np.log(theta))
axs[1].semilogx(theta,ratio,color='#195d75',lw=2.3)
axs[1].axhline(1,color='#777777',ls='--',lw=1)
axs[1].set(xlabel=r'Drift to disorder ratio $\theta=\alpha/\sigma^2$',ylabel='Mean / clean amplitude',ylim=(0,1.04))
axs[1].grid(alpha=.16)
fig.savefig(ROOT/'figures/gamma_scaling.pdf')
fig.savefig(ROOT/'figures/gamma_scaling.png',dpi=180)
plt.close(fig)

rows=[]
for th in (.02,.05,.1,.25,.5,1,2,5):
    mean=np.exp(gammaln(th+.5)-gammaln(th))
    rows.append({'theta':th,'mean_sqrt_gamma':mean,'median_sqrt_gamma':np.sqrt(gamma.ppf(.5,th)),
                 'clean_sqrt_theta':np.sqrt(th),'mean_to_clean':mean/np.sqrt(th),
                 'cost_moment_limit_threshold_r':2*th})
with (ROOT/'tables/gamma_examples.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)

fig,ax=plt.subplots(figsize=(7.5,3.5),constrained_layout=True)
eps=np.linspace(.001,.7,600)
for r,c in zip((1,2,4),colors):
    # sigma=1; stable log cosh
    z=r*eps
    threshold=(np.logaddexp(z,-z)-np.log(2))/(r*eps*eps)
    ax.plot(eps,threshold,lw=2,color=c,label=rf'$r={r}$')
    ax.axhline(r/2,lw=.8,ls=':',color=c)
ax.set(xlabel=r'Disorder size $\varepsilon$',ylabel=r'Required drift $\alpha$',
       title='Exact moment thresholds for symmetric sign disorder (σ = 1)')
ax.legend(title=r'Finite $\mathbb{E} K_s^r$ above each curve',frameon=False,fontsize=9)
ax.grid(alpha=.15)
fig.savefig(ROOT/'figures/cost_thresholds.pdf')
fig.savefig(ROOT/'figures/cost_thresholds.png',dpi=180)
plt.close(fig)
print(json.dumps({'figures':['gamma_scaling.pdf','cost_thresholds.pdf'],
                  'table_rows':len(rows),'kind':'Evaluation of theorem formulas'},indent=2))
