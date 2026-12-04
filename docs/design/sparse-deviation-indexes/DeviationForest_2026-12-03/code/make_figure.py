"""Draw the worked example; standard matplotlib, no external data."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

ROOT = Path(__file__).resolve().parents[1]
BLUE, PURPLE, RED, GOLD = '#175f85', '#7b4598', '#b83e42', '#d18517'
MARKS = {0, 1, 2, 4, 5, 6}
POS = {0:(3.5,3), 1:(1.5,2), 2:(5.5,2), 3:(.5,1), 4:(2.5,1),
       5:(4.5,1),6:(6.5,1)}
for v in range(7,15): POS[v]=(v-7,0)
fig, axs = plt.subplots(1,2,figsize=(11.5,4.0),gridspec_kw={'width_ratios':[1.35,1]})
for ax in axs: ax.set_axis_off()
ax=axs[0]
for v in range(1,15):
    p=(v-1)//2
    col=RED if (p,v)==(1,4) else GOLD if (p,v)==(2,5) else '#bbc6cf'
    ax.plot([POS[p][0],POS[v][0]],[POS[p][1],POS[v][1]],
            color=col,lw=2.1 if col!= '#bbc6cf' else 1.4,
            ls='--' if col==RED else '-',zorder=1)
for v,(x,y) in POS.items():
    ax.scatter(x,y,s=260,color=BLUE if v in MARKS else '#e1e8ed',
               edgecolors='white',linewidths=1.1,zorder=3)
    ax.text(x,y,str(v),ha='center',va='center',fontsize=9,
            color='white' if v in MARKS else '#475867',zorder=4)
ax.add_patch(FancyArrowPatch(POS[4],POS[6],connectionstyle='arc3,rad=-.27',
                            arrowstyle='-',color=PURPLE,lw=2.2,zorder=2))
ax.text(4.0,1.72,'new edge: 3',ha='center',color=PURPLE,fontsize=9)
ax.text(5.18,1.35,'5',color=GOLD,fontsize=10,ha='right')
ax.text(2.02,1.55,'cut',color=RED,fontsize=9,rotation=-32)
ax.set_title('Baseline of 15 vertices, with 3 current deviations',fontsize=11,loc='left',pad=15)
ax.set_xlim(-.5,7.5); ax.set_ylim(-.5,3.4)
ax=axs[1]
pos={0:(1.2,3),1:(0,2),2:(2.4,2),4:(0,0.5),5:(1.6,0.5),6:(3.2,0.5)}
mass={0:1,1:4,2:1,4:3,5:3,6:3}
for u,v in [(0,1),(0,2),(2,5),(2,6)]:
    ax.plot([pos[u][0],pos[v][0]],[pos[u][1],pos[v][1]],color=GOLD if (u,v)==(2,5) else BLUE,lw=2,zorder=1)
ax.plot([pos[1][0],pos[4][0]],[pos[1][1],pos[4][1]],color=RED,lw=1.6,ls='--',alpha=.65,zorder=1)
ax.add_patch(FancyArrowPatch(pos[4],pos[6],connectionstyle='arc3,rad=-.14',arrowstyle='-',color=PURPLE,lw=2.3,zorder=2))
for v,(x,y) in pos.items():
    ax.scatter(x,y,s=350,color=BLUE,edgecolors='white',linewidths=1.1,zorder=3)
    ax.text(x,y,str(v),ha='center',va='center',color='white',fontsize=10,zorder=4)
    ax.text(x+.20,y+.03,f'm={mass[v]}',fontsize=8,color='#485969',va='center')
ax.text(2.1,1.32,'5',color=GOLD,fontsize=10)
ax.text(1.6,.95,'3',color=PURPLE,fontsize=10)
ax.set_title('Maintained kernel: 6 retained vertices',fontsize=11,loc='left',pad=15)
ax.set_xlim(-.5,4.0); ax.set_ylim(-.5,3.4)
fig.text(.04,.02,'Dashed red edge is absent. Purple edge is inserted. Gold edge is reweighted.  m = represented vertex count.',
         fontsize=9,color='#3c4c59')
fig.tight_layout(rect=(0,.07,1,1),w_pad=2)
(ROOT/'figures').mkdir(exist_ok=True)
fig.savefig(ROOT/'figures/kernel_example.pdf',bbox_inches='tight')
fig.savefig(ROOT/'figures/kernel_example.png',dpi=170,bbox_inches='tight')
print('Created kernel_example.pdf and kernel_example.png')
