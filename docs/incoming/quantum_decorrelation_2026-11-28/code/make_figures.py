#!/usr/bin/env python3
"""Publication figures generated directly from the proved exact formulas."""
from pathlib import Path
import csv
import math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / 'figures'
RESULT = ROOT / 'results'
FIG.mkdir(exist_ok=True)
RESULT.mkdir(exist_ok=True)


def occupancy_ratio(n, m):
    if m == 1:
        return 1.0
    expected = -m * math.expm1(n * math.log1p(-1.0 / m))
    return (n - expected) / (n - 1)


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': 10,
        'axes.titlesize': 11, 'axes.labelsize': 10,
        'axes.spines.top': False, 'axes.spines.right': False,
        'pdf.fonttype': 42, 'ps.fonttype': 42,
        'legend.fontsize': 9,
    })
    fig, axes = plt.subplots(1, 2, figsize=(7.5, 3.3), layout='constrained')
    n = 64
    m = np.arange(1, 2*n+1)
    mixed = np.maximum(n-m, 0)/(n-1)
    pure = np.maximum(n-m, 0)/n
    pure[0] = 1
    independent = np.array([occupancy_ratio(n, int(z)) for z in m])
    ax = axes[0]
    ax.plot(m, independent, color='#b55432', lw=2.0, label='Independent donors')
    ax.plot(m, mixed, color='#174d7a', lw=2.2, label='Optimal: all states')
    ax.plot(m[1:], pure[1:], color='#2b8478', lw=1.8, ls='--', label='Optimal: pure states')
    ax.scatter([1], [1], s=18, color='#2b8478', zorder=5)
    ax.axvline(n, color='#777777', lw=.8, ls=':')
    ax.scatter([n], [occupancy_ratio(n, n)], color='#b55432', s=24, zorder=5)
    ax.annotate(f'{occupancy_ratio(n,n):.3f} remains',
                xy=(n,occupancy_ratio(n,n)), xytext=(72,.51),
                arrowprops={'arrowstyle':'-', 'color':'#555555'}, fontsize=9)
    ax.set(title='A. Optimal copy cost (n = 64)', xlabel='Independent input copies, m',
           ylabel='Worst-case retained fraction',
           xlim=(0,128), ylim=(-.025,1.035))
    ax.set_xticks([1,32,64,96,128])
    ax.set_yticks([0,.25,.5,.75,1])
    ax.grid(axis='y', color='#dddddd', lw=.5)
    ax.legend(loc='upper right', frameon=False)

    ax = axes[1]
    s = np.linspace(-5,6,400)
    lam = 2.0**(-s)
    limit = 1 + np.expm1(-lam)/lam
    ax.plot(s,limit,color='#333333',lw=2.2,label='Limiting curve')
    rows=[]
    for sites,color,marker in [(8,'#b55432','s'),(64,'#174d7a','o'),(1024,'#2b8478','^')]:
        center = math.log2(sites)
        times = range(max(0,math.ceil(center-5)),math.floor(center+6)+1)
        xs = [t-center for t in times]
        ys = [occupancy_ratio(sites,2**t) for t in times]
        ax.plot(xs,ys,color=color,marker=marker,ms=3.4,lw=.8,alpha=.85,label=f'n = {sites}')
        rows.extend({'n':sites,'t':t,'ancestor_copies':2**t,'centered_time':t-center,
                     'exact_formula_value':occupancy_ratio(sites,2**t)} for t in times)
    ax.axvline(0,color='#777777',lw=.8,ls=':')
    ax.set(title='B. Repeated random assembly',
           xlabel=r'Rounds relative to $\log_2 n$', ylabel='Worst-case retained fraction',
           xlim=(-5.1,6.1),ylim=(-.025,1.035))
    ax.set_yticks([0,.25,.5,.75,1])
    ax.grid(axis='y', color='#dddddd',lw=.5)
    ax.legend(frameon=False,loc='upper right')
    fig.savefig(FIG/'copy_cost_and_profile.pdf',bbox_inches='tight')
    fig.savefig(FIG/'copy_cost_and_profile.png',dpi=200,bbox_inches='tight')
    plt.close(fig)

    with (RESULT/'copy_cost.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['n','copies','optimal_all_inputs','optimal_pure_inputs','uniform_independent_donors'])
        writer.writerows(zip([n]*len(m),m,mixed,pure,independent))
    with (RESULT/'binary_profile.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader();writer.writerows(rows)
    print('Wrote analytical PDF/PNG figure and two CSV tables.')


if __name__=='__main__':
    main()
