#!/usr/bin/env python3
"""Reproduce the paper's static figures; requires numpy and matplotlib."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent / 'figures'
OUT.mkdir(exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                    'axes.spines.top':False,'axes.spines.right':False,
                    'pdf.fonttype':42,'ps.fonttype':42})
ink, teal, orange = '#172B3A', '#087E8B', '#C45A23'

def save(fig, name):
    fig.savefig(OUT / (name+'.pdf'), bbox_inches='tight')
    fig.savefig(OUT / (name+'.png'), dpi=180, bbox_inches='tight')
    plt.close(fig)

fig, ax = plt.subplots(figsize=(6.9,4.4))
a=np.linspace(0,3,601,endpoint=False); b=np.sqrt(4-a*a/3)
ax.fill_between(a,b,2.55,color=teal,alpha=.13)
ax.axvspan(3,3.45,color=teal,alpha=.13)
ax.plot(a,b,color=teal,lw=2.5)
ax.plot([3,3],[0,2.55],color=teal,lw=1.5)
ax.scatter([0,np.sqrt(3),3],[2,np.sqrt(3),0],c=[orange,ink,orange],s=40,zorder=4)
ax.annotate('Fourth type absent\n$\\alpha=0,\\ \\beta=2$',(0,2),(.18,2.22),color=orange,
            arrowprops={'arrowstyle':'-','color':orange},fontsize=9)
ax.annotate('Known balanced point\n$(\\sqrt{3},\\sqrt{3})$',(np.sqrt(3),np.sqrt(3)),(.82,1.12),
            arrowprops={'arrowstyle':'-','color':ink},fontsize=9)
ax.text(1.65,2.27,'Feasible budgets',color=teal)
ax.text(.55,.62,'Impossible budgets',color=ink)
ax.annotate('Full-rank corner',(3,0),(2.1,.25),fontsize=9,
            arrowprops={'arrowstyle':'-','color':orange},color=orange)
ax.set(xlim=(-.06,3.45),ylim=(-.06,2.55),xlabel='Distinguished rank exponent $\\alpha$',
       ylabel='Common exponent $\\beta$ on the other three types',
       title='$I_{n^3}=A_0+A_1^{\\Gamma_1}+A_2^{\\Gamma_2}+A_3^{\\Gamma_3}$')
ax.grid(alpha=.15);fig.tight_layout();save(fig,'three_factor_frontier')

fig, axes=plt.subplots(1,2,figsize=(10,4))
for ax,(s,t),lim in zip(axes,[(1,1),(2,1)],[2.35,3.4]):
    z=s+t; q=2*(s*s+t*t); threshold=abs(s-t)
    a=np.linspace(0,z,800,endpoint=False)
    b=np.where(a<=threshold,z,np.sqrt(np.maximum(0,q-a*a)))
    ax.fill_between(a,b,lim,color=teal,alpha=.13);ax.axvspan(z,lim,color=teal,alpha=.13)
    ax.plot(a,b,color=teal,lw=2.3);ax.plot([z,z],[0,lim],color=teal,lw=1.3)
    ax.scatter([z],[0],c=orange,s=32,zorder=4)
    ax.set(xlim=(-.04,lim),ylim=(-.04,lim),xlabel='$\\alpha$',ylabel='$\\beta$',
           title=f'Wire rates $s={s},\\ t={t}$')
    ax.grid(alpha=.15)
fig.tight_layout();save(fig,'two_factor_frontiers')

fig,ax=plt.subplots(figsize=(5.5,4.8))
x=np.array([[1.,0.],[-.5,np.sqrt(3)/2],[-.5,-np.sqrt(3)/2]])
sites=np.vstack((x,-x));order=np.argsort(np.arctan2(sites[:,1],sites[:,0]))
poly=sites[order];poly=np.vstack((poly,poly[0]))
ax.fill(poly[:,0],poly[:,1],color=teal,alpha=.06)
ax.plot(poly[:,0],poly[:,1],color=ink,alpha=.3,lw=1)
colors=[teal,orange,'#6B5E9B']
for i in range(3):
    ax.plot([-x[i,0],x[i,0]],[-x[i,1],x[i,1]],'--',color=colors[i],alpha=.55,lw=1.2)
eps=np.array([1,1,-1]); z=(eps[:,None]*x).sum(axis=0); z=z/np.linalg.norm(z);h=.35
for sign in [-1,1]:
    hub=sign*h*z
    for i in range(3):
        pt=sign*eps[i]*x[i]
        ax.plot([hub[0],pt[0]],[hub[1],pt[1]],color=ink,lw=1,alpha=.75)
    ax.scatter([hub[0]],[hub[1]],marker='s',s=40,c=teal,zorder=5)
ax.plot([-h*z[0],h*z[0]],[-h*z[1],h*z[1]],color=teal,lw=3)
for i in range(3):
    for sign in [-1,1]:
        pt=sign*x[i];ax.scatter([pt[0]],[pt[1]],c=colors[i],s=40,zorder=6)
        label=('$x_%d$'%(i+1)) if sign==1 else ('$-x_%d$'%(i+1))
        ax.text(pt[0]*1.17,pt[1]*1.17,label,ha='center',va='center',color=colors[i],fontsize=12)
ax.text(0,-1.28,'$x_1+x_2+x_3=0$; every allowed signed sum has length $2$.',ha='center',fontsize=10)
ax.set_aspect('equal');ax.set_xlim(-1.4,1.4);ax.set_ylim(-1.42,1.25);ax.axis('off')
fig.tight_layout();save(fig,'hexagon_geometry')

fig,ax=plt.subplots(figsize=(6.2,3.7))
k=np.arange(1,5); vals=[3,np.sqrt(5),2,np.sqrt(3)]
ax.plot(k,vals,color=teal,lw=1.7);ax.scatter(k,vals,c=[ink,ink,orange,ink],s=55,zorder=4)
for xx,yy,label in zip(k,vals,['$3$','$\\sqrt{5}$','$2$','$\\sqrt{3}$']):
    ax.annotate(label,(xx,yy),(0,10),textcoords='offset points',ha='center',fontsize=12)
ax.set(xticks=k,xlim=(.75,4.25),ylim=(1.5,3.38),xlabel='Number of permitted partial-transpose types',
       ylabel='Optimal total-rank exponent',title='Identity on three equal tensor factors')
ax.grid(axis='y',alpha=.15);fig.tight_layout();save(fig,'orientation_hierarchy')
print('Created four PDF figures and four PNG previews.')
