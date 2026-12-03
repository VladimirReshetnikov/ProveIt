#!/usr/bin/env python3
"""Create the exact graph-classification figure (no measured timings)."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'figures'
OUT.mkdir(exist_ok=True)
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 11,
                     'pdf.fonttype': 42, 'ps.fonttype': 42})
navy, blue, amber = '#17324d', '#247c9d', '#b96b1d'
fig = plt.figure(figsize=(10.4, 5.8), facecolor='white')
gs = fig.add_gridspec(2, 3, height_ratios=[1.7, 1], hspace=.30, wspace=.25)
graphs = [nx.Graph([(0,1),(1,2),(2,0),(0,3)]), nx.ladder_graph(5), nx.complete_graph(4)]
positions = [{0:(0,0.6),1:(-0.75,-.5),2:(.75,-.5),3:(0,1.5)},
             {i:(i%5, 1 if i<5 else 0) for i in range(10)},
             {0:(0,1.25),1:(-1,-.65),2:(1,-.65),3:(0,0)}]
titles = ['Cactus', 'Series-parallel, not a cactus', 'Contains a tetrahedron minor']
subtitles = [r'$\tau=3$', r'$\tau=25/8$', r'$\tau\geq 27/8$']
colors = [navy, blue, amber]
for k, (g,pos,title,subtitle,color) in enumerate(zip(graphs,positions,titles,subtitles,colors)):
    ax = fig.add_subplot(gs[0,k])
    nx.draw_networkx(g, pos, ax=ax, with_labels=False, node_size=155,
                     node_color=color, edge_color=color, width=2.1)
    ax.set_title(title, fontsize=11, pad=16, color=navy)
    ax.text(.5,-.10,subtitle,transform=ax.transAxes,ha='center',va='top',fontsize=17,color=color)
    ax.margins(.22)
    ax.set_axis_off()
ax = fig.add_subplot(gs[1,:])
ax.set_xlim(2.90,3.57); ax.set_ylim(-.72,.77)
ax.axvspan(25/8,27/8,color='#eceff3',zorder=0)
ax.plot([2.94,3.54],[0,0],color='#9ba8b5',linewidth=1.2,zorder=1)
for x,lab,color in [(3,'3',navy),(25/8,'25/8',blue),(27/8,'27/8',amber)]:
    ax.plot(x,0,'o',color=color,ms=9,zorder=3)
    ax.text(x,-.30,lab,ha='center',fontsize=12,color=color)
ax.annotate('',xy=(3.55,0),xytext=(27/8,0),arrowprops=dict(arrowstyle='->',color=amber,lw=2))
ax.text((25/8+27/8)/2,.30,'No graph exponent in this interval',ha='center',fontsize=11,color=navy)
ax.text((25/8+27/8)/2,-.68,'Exponent in the bond dimension D',ha='center',fontsize=10,color='#536579')
ax.axis('off')
fig.subplots_adjust(left=.055,right=.97,top=.90,bottom=.08)
fig.savefig(OUT/'complexity_boundary.pdf',bbox_inches='tight')
fig.savefig(OUT/'complexity_boundary.png',dpi=180,bbox_inches='tight')
plt.close(fig)
print('Wrote figures/complexity_boundary.pdf and .png')
