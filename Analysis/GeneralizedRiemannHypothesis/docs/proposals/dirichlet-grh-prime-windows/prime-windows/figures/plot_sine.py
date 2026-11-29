#!/usr/bin/env python3
"""Generate sine-window.pdf, the subwindow-filter figure, from its exact formulas."""
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

HERE = Path(__file__).resolve().parent
INK, BLUE, GOLD = '#243346', '#176879', '#965020'
MIDDLE = '#f3e3b8'
plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'mathtext.fontset': 'dejavusans',
    'font.size': 7.4, 'axes.linewidth': 0.65, 'axes.edgecolor': '#727e87',
    'axes.labelcolor': INK, 'text.color': INK, 'xtick.color': INK, 'ytick.color': INK,
    'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False,
})


def mask(u, center, m):
    return np.sin(np.pi * u / (2 * center)) ** (2 * m)


def geometry(m, j):
    width = 1 / (2 * m)
    return width, 0.5 + (j + 0.5) * width


fig, (left, right) = plt.subplots(1, 2, figsize=(6.25, 1.93))
fig.subplots_adjust(left=0.077, bottom=0.243, right=0.98, top=0.82, wspace=0.35)
for ax in (left, right):
    ax.tick_params(length=2.5, width=0.65, pad=2.5, labelsize=7.2)
    ax.set_axisbelow(True)
    ax.grid(axis='y', color='#e8ebed', linewidth=0.55)
    ax.spines['left'].set_bounds(None, 1)

u = np.linspace(0, 1, 1001)
m = 4
for j in range(m):
    w, c = geometry(m, j)
    left.axvspan(c - w / 32, c + w / 32, color=MIDDLE, lw=0, zorder=0)
    y = mask(u, c, m)
    left.plot(u, y, color='#aeb9bf', lw=0.72, zorder=1)
    local = np.linspace(c-w/2, c+w/2, 100)
    left.plot(local, mask(local, c, m), color=BLUE, lw=1.65, zorder=3)
    left.plot(c, 1, 'o', ms=2.75, color=BLUE, zorder=4)
left.axvline(0.5, color='#61717d', lw=0.6, ls=(0, (2, 2)), zorder=1)
left.set(xlim=(0, 1), ylim=(-0.018, 1.035), xticks=[0, .25, .5, .75, 1],
         xticklabels=['0', '.25', '.5', '.75', '1'], yticks=[0,.5,1],
         yticklabels=['0','.5','1'], xlabel=r'$u$ in the prescribed window', ylabel='Filter value')
left.set_title('Four subwindows in the upper half', loc='left', fontsize=8.1, fontweight='semibold', pad=7)

v = np.linspace(-.5, .5, 501)
right.axvspan(-1/32,1/32, color=MIDDLE, lw=0, zorder=0)
profiles = [(2, GOLD, '-'), (8, BLUE, (0,(4,2))), (32, INK, (0,(1.4,1.2)))]
handles=[]
for m, color, style in profiles:
    w,c = geometry(m, 0)
    right.plot(v, mask(c+w*v, c, m), color=color, ls=style, lw=1.2)
    handles.append(Line2D([0],[0],color=color,ls=style,lw=1.2,label=fr'${m}$'))
right.set(xlim=(-.5,.5),ylim=(.79,1.009),xticks=[-.5,-.25,0,.25,.5],
          xticklabels=['−.5','−.25','0','.25','.5'],yticks=[.8,.9,1],yticklabels=['.8','.9','1'],
          xlabel=r'Local position $(u-c_0)/w$')
right.set_title('First subwindow at three orders', loc='left', fontsize=8.1,fontweight='semibold',pad=7)
right.legend(handles=handles,loc='lower center',bbox_to_anchor=(.5,.06),frameon=False,ncol=3,
             title=r'$m$',title_fontsize=6.6, fontsize=6.8,handlelength=1.35,handletextpad=.3,
             columnspacing=.68,borderpad=0,labelspacing=.12)
fig.savefig(HERE/'sine-window.pdf',metadata={'Title':'Sine-power filters on the upper-half subwindows',
                                           'CreationDate': None, 'ModDate':None})
