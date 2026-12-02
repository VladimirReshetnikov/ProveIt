"""Reproduce the paper's figures from exact census formulas.

Requires matplotlib and mpmath. All finite probabilities use exact integers;
mpmath is used only for the convergent infinite products and plotting data.
"""
from pathlib import Path
from fractions import Fraction
import json
import math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import mpmath as mp
from verify_exact import census, gaussian

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / 'figures'
DATA = ROOT / 'data'
FIG.mkdir(exist_ok=True)
DATA.mkdir(exist_ok=True)
mp.mp.dps = 70
P = mp.fprod(1-mp.power(2,-i) for i in range(1,250))
C = mp.fprod(1-mp.power(2,-(2*i-1)) for i in range(1,180))
kappa = C*P

def atom(d):
    pd = C*mp.power(2,-d*(d-1)/2)/mp.fprod(1-mp.power(2,-i) for i in range(1,d+1))
    return pd*mp.power(2,-d-1)

laws = []
for parity in (0,1):
    zeros = (1 + (-1 if parity == 0 else 1)*kappa)/2
    laws.append({'parity':parity,'zero_mass':str(zeros),
                 'atoms':[{'d':d,'absolute_location':str(mp.power(2,mp.mpf(d)/2)),
                           'mass_at_each_sign':str(atom(d))} for d in range(parity,20,2)]})
payload = {'C':str(C),'P':str(P),'kappa':str(kappa),'laws':laws,
           'common_even_moments':{str(2*j):math.prod(1+2**i for i in range(1,j)) for j in range(1,9)},
           'truncation_note':'Infinite products are truncated beyond 180/249 factors at 70-digit precision; decimals are illustrations, not interval certificates.'}
(DATA/'limit_laws.json').write_text(json.dumps(payload,indent=2)+'\n')

plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.titlesize':12,
                     'axes.labelsize':10,'axes.spines.top':False,'axes.spines.right':False,
                     'savefig.bbox':'tight','pdf.fonttype':42})
colors=['#126a75','#a64c32']
fig,axs=plt.subplots(1,2,figsize=(10.2,3.8),sharey=True)
for p,ax in enumerate(axs):
    xs=[0.0]; ys=[float(laws[p]['zero_mass'])]
    for d in range(p,8,2):
        v=2**(d/2)
        xs.extend([-v,v]); ys.extend([float(atom(d)),float(atom(d))])
    ax.vlines(xs,0,ys,color=colors[p],lw=2.0)
    ax.scatter(xs,ys,color=colors[p],s=24,zorder=3)
    ax.set_xlim(-6,6);ax.set_ylim(0,0.61)
    ax.set_xlabel('Normalized rank fluctuation')
    ax.set_title(('Even dimension' if p==0 else 'Odd dimension')+' limit')
    ax.grid(axis='y',alpha=.2)
    ax.text(.97,.96,'P(0) = '+format(float(laws[p]['zero_mass']),'.6f'),
            transform=ax.transAxes,ha='right',va='top',fontsize=10)
axs[0].set_ylabel('Probability at each atom')
fig.text(.5,-.015,'Atoms outside the displayed interval have total mass below 0.000003 in either law.',ha='center',fontsize=9,color='#444444')
fig.tight_layout()
fig.savefig(FIG/'parity_laws.pdf');fig.savefig(FIG/'parity_laws.png',dpi=180)
plt.close(fig)

fig,ax=plt.subplots(figsize=(8.8,3.6))
for p in (0,1):
    ms=list(range(2+p,31,2))
    zs=[]
    for m in ms:
        dist,_=census(m,m)
        zs.append(float(Fraction(dist.get(0,0),gaussian(2*m,m))))
    ax.plot(ms,zs,'o-',color=colors[p],lw=1.5,ms=4,label=('Even' if p==0 else 'Odd')+' m')
    ax.axhline(float(laws[p]['zero_mass']),color=colors[p],ls='--',alpha=.6,lw=1)
ax.set_xlabel(r'm, with [K:Q] = $2^{2m}$ and [F:Q] = $2^m$')
ax.set_ylabel(r'Probability that rank equals $2^{m-1}$')
ax.set_ylim(.20,.60);ax.set_xlim(1,31)
ax.grid(axis='y',alpha=.2);ax.legend(frameon=False,ncol=2)
fig.tight_layout();fig.savefig(FIG/'zero_mass.pdf');fig.savefig(FIG/'zero_mass.png',dpi=180)
plt.close(fig)
print('Saved two vector PDF figures, PNG previews, and data/limit_laws.json.')
print('Even zero mass:',laws[0]['zero_mass'])
print('Odd zero mass:',laws[1]['zero_mass'])
