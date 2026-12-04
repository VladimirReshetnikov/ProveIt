#!/usr/bin/env python3
"""Plot measured review counters; no synthetic timing data."""
from pathlib import Path
import csv
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent

def main():
    structural = json.loads((ROOT / 'analysis/structural_audit_results.json').read_text())
    cdfr = json.loads((ROOT / 'analysis/tests/cdfr_independent_probes.json').read_text())
    apft = json.loads((ROOT / 'analysis/tests/apft_cold_queries.json').read_text())
    completed = [r for r in apft['cold_concat_chains'] if r['status'] == 'ok']
    apft_blocks = [r['two_element_blocks'] for r in completed]
    apft_nodes = [r['tree_nodes'] for r in completed]
    plt.rcParams.update({'font.family':'DejaVu Sans', 'font.size':9,
                         'axes.spines.top':False, 'axes.spines.right':False,
                         'axes.titleweight':'bold', 'pdf.fonttype':42})
    fig, axs = plt.subplots(2, 2, figsize=(7.4, 6.1), constrained_layout=True)
    navy, teal, rust = '#183952', '#006e71', '#994125'
    rows=[]
    a=structural['afsd_materialization']
    axs[0,0].loglog([v['n'] for v in a], [v['materialized_elements'] for v in a], 'o-', color=rust)
    axs[0,0].set(title='AFSD: action then endpoint push', xlabel='Current length n', ylabel='Elements materialized')
    rows += [dict(probe='afsd_action_push',x=v['n'],x_unit='elements',work=v['materialized_elements'],work_unit='materialized_elements') for v in a]
    a=cdfr['unequal_height_queries']
    for key,label,color,marker in [('lcp_flatten_visits','LCP',navy,'o'),('diff_flatten_visits','Diff (one hunk)',teal,'s')]:
        axs[0,1].loglog([v['n'] for v in a],[v[key] for v in a],marker+'-',label=label,color=color)
        rows += [dict(probe='cdfr_'+key,x=v['n'],x_unit='characters',work=v[key],work_unit='flatten_helper_calls') for v in a]
    axs[0,1].set(title='CDFR: fixed 64-character prefix',xlabel='Longer word length n',ylabel='Flatten-helper visits')
    axs[0,1].legend(frameon=False,fontsize=8)
    a=structural['llfd_split_counts']
    axs[1,0].plot([v['height'] for v in a],[v['unpack_calls'] for v in a],'o-',color=navy)
    axs[1,0].set(title='LLFD: split shared tower, B = 4',xlabel='Core height h',ylabel='Node-unpack calls')
    rows += [dict(probe='llfd_split',x=v['height'],x_unit='levels',work=v['unpack_calls'],work_unit='node_unpack_calls') for v in a]
    axs[1,1].plot(apft_blocks,apft_nodes,'o-',color=teal)
    axs[1,1].set(title='APFT: cold lookup at index 1',xlabel='Concatenated two-element blocks',ylabel='New tree nodes')
    axs[1,1].text(.04,.94,'512 blocks: recursion failure',transform=axs[1,1].transAxes,va='top',fontsize=8,color=rust)
    rows += [dict(probe='apft_cold_near_front',x=x,x_unit='two_element_blocks',work=y,work_unit='new_tree_nodes') for x,y in zip(apft_blocks,apft_nodes)]
    for ax in axs.flat:
        ax.grid(True,alpha=.18)
    (ROOT/'figures').mkdir(exist_ok=True)
    fig.savefig(ROOT/'figures/audit_counts.pdf',bbox_inches='tight')
    fig.savefig(ROOT/'figures/audit_counts.png',dpi=170,bbox_inches='tight')
    with (ROOT/'audit_counts.csv').open('w',newline='') as file:
        writer=csv.DictWriter(file,fieldnames=['probe','x','x_unit','work','work_unit'])
        writer.writeheader();writer.writerows(rows)
    print('Wrote audit figure and audit_counts.csv')

if __name__=='__main__':
    main()
