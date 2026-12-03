"""Draw the proved logarithmic-exponent phase diagram (not timing data).

For T = J_2^(tensor m) tensor Z_r, m=floor(b log_2 r),
the exponent of r in C(T)/N is max(0, 1/2-b).
Matplotlib is needed only to regenerate the figure.
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

out = Path(__file__).resolve().parent / 'figures'
out.mkdir(exist_ok=True)
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 11,
                     'axes.spines.top': False, 'axes.spines.right': False,
                     'pdf.fonttype': 42})
b = np.linspace(0, 0.85, 401)
g = np.maximum(0, 0.5-b)
fig, ax = plt.subplots(figsize=(8.0, 4.4), constrained_layout=True)
fig.patch.set_facecolor('white')
ax.axvspan(0.5, 0.85, color='#e9f1eb', zorder=0)
ax.plot(b, g, color='#1d4866', lw=3.2)
ax.axvline(0.5, color='#9a6826', ls='--', lw=1.3)
ax.scatter([0.5], [0], s=65, facecolor='white', edgecolor='#9a6826', lw=1.8, zorder=5)
ax.text(0.17, 0.39, r'$C/N=r^{1/2-b+o(1)}$', color='#1d4866', fontsize=13)
ax.text(0.67, 0.28, r'$C=\Theta(N)$', color='#286043', ha='center', fontsize=14)
ax.text(0.67, 0.215, 'for every fixed b > 1/2', color='#286043', ha='center', fontsize=10)
ax.annotate('Boundary: exponent 0;\nlinear endpoint not proved', xy=(0.5, 0.004),
            xytext=(0.035, 0.16), fontsize=9.5, color='#85561f',
            arrowprops={'arrowstyle':'-', 'color':'#9a6826'})
ax.set(xlim=(0, 0.85), ylim=(-0.025, 0.54),
       xlabel=r'Rank-loss parameter $b=m/\log_2 r$',
       ylabel=r'Exponent $\gamma$ in $C/N=r^{\gamma+o(1)}$')
ax.set_xticks([0, .1, .2, .3, .4, .5, .6, .7, .8])
ax.set_yticks([0, .1, .2, .3, .4, .5])
ax.grid(axis='y', alpha=.17)
fig.savefig(out / 'singular_phase.pdf')
fig.savefig(out / 'singular_phase.png', dpi=180)
print('Created figures/singular_phase.pdf and figures/singular_phase.png')
