#!/usr/bin/env python3
"""Reproduce the manuscript figures; Python 3, numpy, scipy, matplotlib."""
from pathlib import Path
import math
import json
import numpy as np
from scipy.special import gammaln, logsumexp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / 'figures'
FIG.mkdir(exist_ok=True)
DATA = ROOT / 'data'
DATA.mkdir(exist_ok=True)

def compositions(n, m):
    if m == 1:
        yield (n,)
    else:
        for k in range(n + 1):
            for tail in compositions(n-k, m-1):
                yield (k,) + tail

def log_subrank(n, m, q):
    counts = np.array(list(compositions(n, m)), dtype=float)
    logs = gammaln(n+1) - gammaln(counts+1).sum(axis=1)
    return float(logsumexp(logs + counts.min(axis=1)*math.log(q)))

def constant(m, q, r):
    def choose(n, k):
        return math.comb(n, k) if n >= k >= 0 else 0
    series = math.fsum(q**(-j)*(choose(r+m*j+m-1,m-1)-choose(r+m*j-1,m-1))
                       for j in range(300))
    return m**(m/2)/(2*math.pi)**((m-1)/2)*q**(-r/m)*series

plt.rcParams.update({'font.family':'DejaVu Sans', 'font.size':10,
    'axes.spines.top':False, 'axes.spines.right':False,
    'axes.labelcolor':'#162d3c', 'text.color':'#162d3c',
    'axes.titleweight':'bold', 'figure.dpi':160, 'savefig.bbox':'tight'})
teal, orange, ink = '#087f8c', '#c96e28', '#162d3c'

fig, axes = plt.subplots(1, 2, figsize=(10.2,3.8), constrained_layout=True)
m,q = 4,16
ns = np.arange(1,25)
rates = np.array([log_subrank(int(n),m,q)/(n*math.log(2)) for n in ns])
ax=axes[0]
ax.plot(ns,rates,'o-',color=teal,ms=3,label='Exact finite-power rate')
ax.axhline(math.log2(m*q**(1/m)),color=ink,ls='--',label='Asymptotic rate')
ax.axhline(math.log2(q+m-1),color=orange,ls=':',label='All-flattening upper bound')
ax.axvspan(.8,m-.5,color=teal,alpha=.08)
ax.set(xlabel='Number of copies n',ylabel='log₂ Q(Xⁿ) / n',xlim=(.8,24.5),
       title='A precise activation delay',ylim=(1.9,4.45))
ax.text(1.15,2.35,'No additional labels\nfor n < 4',fontsize=9)
ax.legend(frameon=False,loc='center right',fontsize=8)

m,q=2,4
ax=axes[1]
prefactor_rows=[]
for r,color,label in [(0,teal,'Even powers'),(1,orange,'Odd powers')]:
    ns=np.arange(8+r,201,2)
    lam=m*q**(1/m)
    vals=np.array([math.exp(log_subrank(int(n),m,q)-n*math.log(lam))*n**.5 for n in ns])
    ax.plot(ns,vals,color=color,label=label)
    c=constant(m,q,r)
    ax.axhline(c,color=color,ls='--',alpha=.7)
    prefactor_rows.extend({'n':int(n),'scaled_subrank':float(v),'residue':r,'limit':c}
                          for n,v in zip(ns,vals))
ax.set(xlabel='Number of copies n',ylabel='√n Q(Xⁿ) / 4ⁿ',
       title='The leading constant remembers parity')
ax.legend(frameon=False,fontsize=9)
fig.savefig(FIG/'activation_and_prefactor.pdf')
fig.savefig(FIG/'activation_and_prefactor.png')
plt.close(fig)

fig,ax=plt.subplots(figsize=(6.8,3.5),constrained_layout=True)
qs=np.arange(2,257)
ax.plot(qs,qs+1,color=orange,label='Y: exact asymptotic subrank q + 1')
ax.plot(qs,2*np.sqrt(qs),color=teal,label='X: exact asymptotic subrank 2√q')
ax.set(xlabel='Wire dimension q',ylabel='Asymptotic subrank',
       title='Identical ranks across every bipartition')
ax.legend(frameon=False,fontsize=9)
ax.text(85,43,'Both flattening profiles: (q+1, 2q, q+1)',fontsize=9)
fig.savefig(FIG/'same_flattenings.pdf')
fig.savefig(FIG/'same_flattenings.png')
plt.close(fig)

(DATA/'figure_data.json').write_text(json.dumps({'activation':[
    {'n':int(n),'m':4,'q':16,'log2_subrank_per_copy':float(v)}
    for n,v in zip(np.arange(1,25),rates)],'prefactor':prefactor_rows},indent=2)+'\n')
print('Rebuilt 2 PDF figures, 2 PNG previews, and data/figure_data.json.')
