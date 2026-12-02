#!/usr/bin/env python3
"""Evaluate proved parametric formulas and draw the research figure."""
from pathlib import Path
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from verify_currents import radial_from_L

ROOT=Path(__file__).resolve().parent.parent
mp.mp.dps=75
plt.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','axes.spines.top':False,
                     'axes.spines.right':False,'axes.labelcolor':'#263746','text.color':'#263746',
                     'xtick.color':'#52616d','ytick.color':'#52616d','axes.edgecolor':'#9aa6af'})
fig,(ax,bx)=plt.subplots(1,2,figsize=(10.4,4.05),constrained_layout=True)
K=mp.sqrt(2/mp.pi); rc=mp.mpf(2)/3*K; Ec=1/mp.pi
Ls=np.concatenate((np.linspace(-float(K/mp.sqrt(2)),0,230),np.linspace(0,1.25,270)[1:]))
rows=[radial_from_L(2,mp.mpf(1),mp.mpf(float(L))) for L in Ls]
rs=np.array([float(x[2]) for x in rows]); es=np.array([float(x[3]) for x in rows])
ax.plot(rs,es,color='#175b8c',lw=2.3,label='Exact continuum minimum')
tangent=float(Ec)+float(K)*(rs-float(rc))
ax.plot(rs,tangent,color='#b16c33',ls='--',lw=1.4,label='Tangent at transition')
ax.axvline(float(rc),color='#8c99a3',ls=':',lw=1.2)
ax.scatter([float(rc)],[float(Ec)],s=30,color='#b16c33',zorder=4)
ax.text(float(rc)+.03,float(Ec)-.13,r'$r_c=\frac{2}{3}\sqrt{2/\pi}$',fontsize=10)
ax.set(xlim=(0,1.25),ylim=(0,1.65),xlabel='Mean signed radius r',ylabel='Energy per internal component')
ax.set_title('Exact two-dimensional energy',loc='left',weight='bold',pad=12)
ax.legend(frameon=False,fontsize=8.5,loc='upper left')
colors={2:'#175b8c',3:'#a15a2b',4:'#348575'}
for d in (2,3,4):
    rr=[]; zz=[]
    for L in np.geomspace(1e-4,.12,180):
        kk,U,r,e=radial_from_L(d,mp.mpf(1),mp.mpf(float(L)))
        crit=mp.mpf(d)/(d+1)*kk
        ec=mp.mpf(d)/(d+2)*kk*kk
        delta=r-crit
        coeff=mp.mpf(d)/(d+1)*kk**(mp.mpf(d-1)/d)
        rr.append(float(delta));zz.append(float((e-ec-kk*delta)/coeff))
    x=np.array(rr);y=np.array(zz)
    bx.loglog(x,y,lw=2,color=colors[d],label=f'd = {d}: exponent {1+1/d:.3g}')
    bx.loglog(x,x**(1+1/d),lw=.9,ls='--',color=colors[d],alpha=.7)
bx.set(xlim=(1e-12,3e-2),ylim=(1e-17,3e-3),xlabel=r'Current distance $\delta=r-r_c>0$',
       ylabel='Nonlinear residual / leading coefficient')
bx.set_title('Dimension-dependent singularity',loc='left',weight='bold',pad=12)
bx.legend(frameon=False,fontsize=8.5,loc='upper left')
bx.grid(which='major',alpha=.15)
for suffix in ('pdf','png'):
    fig.savefig(ROOT/'figures'/f'continuum_transition.{suffix}',dpi=180)
print('Wrote figures/continuum_transition.pdf and .png')
