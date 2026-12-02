#!/usr/bin/env python3
"""Plot the proved scalar upper envelope, not a numerical phase diagram."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parents[1]
out = root / 'figures'
out.mkdir(exist_ok=True)
x = np.linspace(0, 1.25, 1500)
y = x - np.power(x, 2 / 3)
a, b = 8 / 27, 4 / 27
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 11,
                     'pdf.fonttype': 42, 'ps.fonttype': 42,
                     'axes.spines.top': False, 'axes.spines.right': False})
fig, ax = plt.subplots(figsize=(7.0, 3.7), constrained_layout=True)
ax.axhline(0, color='#6b7280', lw=0.8)
ax.axvspan(0, a, color='#e8f2f8', alpha=1, label='Common basin')
ax.plot(x, y, color='#12536c', lw=2.4,
        label=r'Upper envelope $x-x^{2/3}$')
ax.scatter([a], [-b], color='#ad3c42', zorder=5)
ax.vlines(a, -b, 0, color='#ad3c42', ls='--', lw=1)
ax.hlines(-b, 0, a, color='#ad3c42', ls='--', lw=1)
ax.annotate(r'$a_B/d_B=8/27$' + '\n' + r'$-b_B/(M^6/B^2)=-4/27$',
            xy=(a, -b), xytext=(.55, -.19),
            arrowprops={'arrowstyle':'-', 'color':'#ad3c42'},
            color='#803238', fontsize=10)
ax.set_xlabel(r'Normalized deficit $x=q/d_B$,  $d_B=(1-p)^6/B^3$')
ax.set_ylabel(r'Objective divided by $(1-p)^6/B^2$')
ax.set_xlim(0, 1.25)
ax.set_ylim(-.215, .11)
ax.legend(loc='upper left', frameon=False, fontsize=9)
for extension in ['pdf', 'svg', 'png']:
    fig.savefig(out / ('barrier_envelope.' + extension), dpi=180)
plt.close(fig)
print('Created analytic barrier-envelope PDF, SVG, and PNG.')
