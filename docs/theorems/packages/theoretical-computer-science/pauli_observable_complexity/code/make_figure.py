#!/usr/bin/env python3
"""Static publication figure; no theorem verification uses these floats."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
x = np.linspace(0, 2, 1001)
minimum = np.maximum(1, x)
maximum = x.copy()
left = x <= 4/3
maximum[left] = 1 + x[left]**2/(8*(2-x[left]))
plt.rcParams.update({'font.size': 11, 'axes.spines.top': False,
                     'axes.spines.right': False, 'pdf.fonttype': 42,
                     'font.family': 'DejaVu Sans'})
fig, ax = plt.subplots(figsize=(8.3, 4.7), layout='constrained')
ax.fill_between(x, minimum, maximum, color='#A7D8DE', alpha=.8,
                label='Range of optimal exponents')
ax.plot(x, minimum, color='#006D77', lw=2.1, label='Easiest family')
ax.plot(x, maximum, color='#C45B32', lw=2.1, label='Hardest family')
ax.axvline(4/3, color='#79868D', ls='--', lw=1)
ax.plot([1, 1], [1, 9/8], color='#17324D', lw=2.5)
ax.scatter([1, 1], [1, 9/8], color='#17324D', s=28, zorder=4)
ax.annotate('Same $N$ inputs and $N$ outputs:\nexponents $1$ and $9/8$',
            xy=(1, 1.0625), xytext=(.25, 1.36), fontsize=10,
            arrowprops={'arrowstyle':'->', 'color':'#17324D'}, color='#17324D')
ax.annotate('Every family reaches\nthe output-size exponent',
            xy=(1.6, 1.6), xytext=(1.01, 1.90), fontsize=10,
            arrowprops={'arrowstyle':'->', 'color':'#17324D'}, color='#17324D')
ax.text(4/3+.025, .945, r'$4/3$', color='#52616B', va='bottom')
ax.set(xlim=(0, 2.02), ylim=(.91, 2.05),
       xlabel=r'Output exponent $\kappa$: number of moments $M=N^\kappa$',
       ylabel=r'Optimal arithmetic exponent in $N$')
ax.set_xticks([0, .5, 1, 1.5, 2])
ax.set_yticks([1, 9/8, 4/3, 1.5, 1.75, 2],
              ['1', '9/8', '4/3', '1.5', '1.75', '2'])
ax.grid(axis='y', color='#E3E8EA', lw=.65)
ax.legend(loc='upper left', fontsize=9, frameon=False)
out = root/'figures'
out.mkdir(exist_ok=True)
fig.savefig(out/'pure_state_frontier.pdf')
fig.savefig(out/'pure_state_frontier.png', dpi=180)
print('Wrote figures/pure_state_frontier.pdf and .png')
