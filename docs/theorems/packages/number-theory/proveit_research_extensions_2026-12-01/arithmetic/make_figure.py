#!/usr/bin/env python3
"""Render the exact limiting atomic laws recorded by verify_cubic.py."""
import json
from pathlib import Path
from collections import defaultdict

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import mpmath as mp

root=Path(__file__).parent
data=json.loads((root/'verification.json').read_text())['limiting_laws']
mp.mp.dps=60
C=mp.mpf(data['C'])
plt.rcParams.update({'font.family':'serif','font.size':10,'axes.titlesize':12,
                     'axes.labelsize':10,'pdf.fonttype':42,'ps.fonttype':42})
fig,axes=plt.subplots(1,2,figsize=(10.2,3.65),sharey=True)
colors=['#1b6c75','#b16b3b']
for eps,ax in enumerate(axes):
    cubic=defaultdict(float)
    for a in data['laws'][eps]['atoms_above_1e-18']:
        cubic[abs(a['value'])]+=a['probability']
    quad=defaultdict(float)
    nonzero=0
    for h in range(eps,35,2):
        P=mp.fprod(1-mp.mpf(2)**(-i) for i in range(1,h+1))
        pi=C*mp.mpf(2)**(-h*(h-1)//2)/P
        mass=float(pi*mp.mpf(2)**(-h))
        quad[float(mp.mpf(2)**(mp.mpf(h)/2))]+=mass
        nonzero+=mass
    quad[0]=1-nonzero
    for law,color,offset,label in [(cubic,colors[0],-.04,'Cubic pattern'),
                                   (quad,colors[1],.04,'Quadratic predecessor')]:
        xs=sorted(x for x in law if x<=6.2 and law[x]>=.0002)
        ax.vlines([x+offset for x in xs],0,[law[x] for x in xs],color=color,lw=2,alpha=.8)
        ax.scatter([x+offset for x in xs],[law[x] for x in xs],color=color,s=28,label=label,zorder=3)
    ax.set_title('Even subfield dimension' if eps==0 else 'Odd subfield dimension',loc='left')
    ax.set_xlim(-.25,6.25)
    ax.set_ylim(0,.65)
    ax.set_xticks(range(7))
    ax.set_xlabel(r'Absolute normalized rank deficit $|X|$')
    ax.spines[['top','right']].set_visible(False)
    ax.grid(axis='y',alpha=.22)
    ax.text(.98,.96,rf'Cubic zero mass: {float(data["laws"][eps]["zero_mass"]):.6f}',
            transform=ax.transAxes,ha='right',va='top',fontsize=9,color=colors[0])
axes[0].set_ylabel('Probability mass')
axes[1].legend(loc='upper right',bbox_to_anchor=(1,.86),frameon=False,fontsize=9)
fig.text(.01,.01,'Each nonzero stem combines the two symmetric signs. Stems are offset slightly for legibility; omitted tails are specified by the exact series.',fontsize=8,color='#444444')
fig.tight_layout(rect=(0,.055,1,1))
fig.savefig(root/'cubic_laws.pdf',bbox_inches='tight')
fig.savefig(root/'cubic_laws.png',dpi=180,bbox_inches='tight')
print('Created cubic_laws.pdf and cubic_laws.png')
