#!/usr/bin/env python3
"""Reproduce the exact-exponent plot; requires matplotlib and numpy."""
from pathlib import Path
import csv
from fractions import Fraction

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parents[1] / 'figures'
OUT.mkdir(parents=True, exist_ok=True)

rho = np.linspace(0.0, 1.0, 1001)
scalar = 1.0 + rho + rho*rho/4.0
full = np.full_like(rho, 2.0)
mask = rho > 0.5
full[mask] = 1.0+rho[mask]+1.0/(4.0*rho[mask])

plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 11,
    'axes.spines.top': False, 'axes.spines.right': False,
    'axes.edgecolor': '#9ca3af', 'axes.labelcolor': '#172554',
    'xtick.color': '#334155', 'ytick.color': '#334155',
    'pdf.fonttype': 42, 'ps.fonttype': 42,
})
fig, ax = plt.subplots(figsize=(7.5, 4.4), constrained_layout=True)
ax.fill_between(rho, scalar, full, color='#dbeafe', alpha=0.7)
ax.plot(rho, full, color='#1d4ed8', linewidth=2.5,
        label=r'Full inverse: $\Psi(\rho)$')
ax.plot(rho, scalar, color='#b45309', linewidth=2.5,
        label=r'Scalar determinant / latent inverse: $\Phi(\rho)$')
ax.plot(rho, 1.0+rho, color='#64748b', linewidth=1.5,
        linestyle='--', label=r'Input size: $1+\rho$')
ax.axvline(0.5, color='#94a3b8', linewidth=0.9, linestyle=':')
ax.scatter([0.5, 1], [2, 2.25], color='#1d4ed8', s=24, zorder=5)
ax.scatter([0.5], [25/16], color='#b45309', s=24, zorder=5)
ax.annotate(r'$r=\sqrt{n}$', xy=(0.5, 2), xytext=(0.38, 2.14),
            color='#1e40af', arrowprops={'arrowstyle': '-', 'color': '#94a3b8'})
ax.annotate(r'$25/16$', xy=(0.5,25/16), xytext=(0.52,1.51),
            color='#92400e')
ax.set_xlim(0, 1.015)
ax.set_ylim(0.98, 2.33)
ax.set_xticks([0,0.25,0.5,0.75,1])
ax.set_yticks([1,1.25,1.5,1.75,2,2.25])
ax.set_xlabel(r'Latent-rank exponent $\rho$, where $r=\Theta(n^\rho)$')
ax.set_ylabel('Optimal arithmetic exponent in n')
ax.grid(axis='y', color='#e2e8f0', linewidth=0.7)
ax.set_axisbelow(True)
ax.legend(loc='lower right', frameon=False, fontsize=9)
fig.savefig(OUT/'exponent_curves.pdf', bbox_inches='tight')
fig.savefig(OUT/'exponent_curves.png', dpi=200, bbox_inches='tight')
plt.close(fig)

with (OUT/'exponent_values.csv').open('w', newline='') as f:
    writer = csv.writer(f)
    writer.writerow(['rho', 'input_exponent', 'determinant_exponent', 'full_inverse_exponent'])
    for k in range(101):
        r = Fraction(k,100)
        p = 1+r+r*r/4
        q = Fraction(2) if r<=Fraction(1,2) else 1+r+1/(4*r)
        writer.writerow([str(r),str(1+r),str(p),str(q)])

print('Wrote exponent_curves.pdf, exponent_curves.png, exponent_values.csv')
