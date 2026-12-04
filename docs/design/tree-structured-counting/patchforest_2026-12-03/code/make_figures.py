#!/usr/bin/env python3
"""Render the exact operation-count figure from recorded experiment data."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
with (ROOT / 'verification' / 'patchfold_base_scaling.csv').open() as f:
    base = list(csv.DictReader(f))
with (ROOT / 'verification' / 'patchfold_support_scaling.csv').open() as f:
    support = list(csv.DictReader(f))
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9,
                     'axes.spines.top': False, 'axes.spines.right': False,
                     'axes.titleweight': 'bold', 'pdf.fonttype': 42})
fig, ax = plt.subplots(1, 2, figsize=(9.5, 3.35), constrained_layout=True)
xs = [int(r['n']) for r in base]
for name, label, color, marker in [
    ('monoid_operations', 'Monoid multiplications', '#007f79', 'o'),
    ('node_allocations', 'New AVL nodes', '#ba6b2a', 's')]:
    ax[0].plot(xs, [int(r[name]) for r in base], marker=marker,
               linewidth=1.8, color=color, label=label)
ax[0].set_xscale('log', base=2)
ax[0].set_xticks(xs, ['256', '1,024', '4,096', '16,384'])
ax[0].set_ylim(0, 3100)
ax[0].set_xlabel('Baseline length n')
ax[0].set_ylabel('Total count for 208 operations')
ax[0].set_title('(a) Fixed sparse transcript, peak k = 16', fontsize=10)
ax[0].grid(axis='y', alpha=.18)
ax[0].legend(loc='center left', fontsize=8, frameon=False)
for op, label, color, marker in [
    ('point_set', 'Point assignment', '#445b85', 'o'),
    ('interval_restore', 'Interval restoration', '#007f79', 's'),
    ('interval_copy', 'Interval copy', '#ba6b2a', '^')]:
    rows = [r for r in support if r['operation'] == op and int(r['support']) >= 4]
    ax[1].plot([int(r['support']) for r in rows],
               [int(r['node_allocations']) for r in rows],
               marker=marker, markersize=3.8, linewidth=1.5, color=color, label=label)
ax[1].set_xscale('log', base=2)
ax[1].set_xticks([4, 16, 64, 256, 1024, 4096], ['4', '16', '64', '256', '1,024', '4,096'])
ax[1].set_xlabel('Input support k (n = 16,384)')
ax[1].set_ylabel('New AVL nodes in one operation')
ax[1].set_title('(b) Growth with current support', fontsize=10)
ax[1].grid(axis='y', alpha=.18)
ax[1].legend(loc='upper left', fontsize=8, frameon=False)
ax[1].annotate('1,365 patches in interval', xy=(4096, 63), xytext=(110, 57),
               fontsize=8, color='#536571',
               arrowprops={'arrowstyle':'-', 'color':'#536571', 'lw':.7})
out = ROOT / 'figures'
out.mkdir(exist_ok=True)
fig.savefig(out / 'operation_counts.pdf')
fig.savefig(out / 'operation_counts.png', dpi=200)
print('Saved operation_counts.pdf and operation_counts.png')
