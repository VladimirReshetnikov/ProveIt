"""Generate the paper's tables from the saved, measured results."""
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / 'results'


def main():
    verification = json.loads((RESULTS/'verification.json').read_text())
    assert verification['status'] == 'passed'
    counts = verification['checks']
    labels = [
        ('full_run_checks', 'Full-history exact comparisons'),
        ('range_run_checks', 'Subrange exact comparisons'),
        ('symbolic_interval_checks', 'Complete affine-cell comparisons'),
        ('associativity_checks', 'Summary associativity comparisons'),
        ('budget_checks', 'Budget-excess comparisons'),
        ('branching_operations', 'Branching persistent operations'),
        ('split_join_checks', 'Tall-rope split/join boundary checks'),
        ('retained_version_checks', 'Old-version rechecks'),
    ]
    lines = [r'\begin{center}',r'\begin{tabular}{@{}lr@{}}',r'\toprule',
             r'Check category & Passed checks\\',r'\midrule']
    lines += [label+' & '+format(counts[key],',')+r'\\' for key,label in labels]
    lines += [r'\bottomrule',r'\end{tabular}',r'\end{center}']
    (RESULTS/'verification_table.tex').write_text('\n'.join(lines)+'\n')
    rows = list(csv.DictReader((RESULTS/'complexity.csv').open()))
    lines = [r'\begin{table}[ht]',r'\centering',r'\small',
             r'\begin{tabular}{@{}rrrrr@{}}',r'\toprule',
             r'Events & Edit profile visits & Profile nodes built & Query visits & Replay steps\\',
             r'\midrule']
    for row in rows[::2]:
        fields = ['event_count','update_profile_visits','update_profile_nodes',
                  'query_total_visits','direct_event_steps']
        lines.append(' & '.join(format(int(row[k]),',') for k in fields)+r'\\')
    lines += [r'\bottomrule',r'\end{tabular}',
              r'\caption{Measured counts from repeated edits of the same retained base. '+
              r'Profile nodes built include temporary path copies. Query visits include '+
              r'one outer-root visit. Node visits and replay events are different work units.}',
              r'\label{tab:bench}',r'\end{table}']
    (RESULTS/'benchmark_table.tex').write_text('\n'.join(lines)+'\n')
    first,last=rows[0],rows[-1]
    ms=lambda row,key: format(1000*float(row[key]),'.4g')
    timing=(r'At '+format(int(last['event_count']),',')+r' events, five-batch median times were '
            +ms(last,'update_median_seconds')+r'\,ms for a first-event edit, '
            +ms(last,'query_median_seconds')+r'\,ms for an indexed full-cost query, and '
            +ms(last,'replay_median_seconds')+r'\,ms for direct replay. At '
            +format(int(first['event_count']),',')+r' events, the edit took '
            +ms(first,'update_median_seconds')+r'\,ms while replay took '
            +ms(first,'replay_median_seconds')+r'\,ms. Thus small-instance edit overhead is visible. '
            +r'These measurements compare this Python prototype with its direct simulator, '
            +r'not with a production Durable7 implementation. They do not replace the arithmetic proof.'+'\n')
    (RESULTS/'timing_summary.tex').write_text(timing)
    print('Generated paper tables and timing summary from saved JSON/CSV.')


if __name__ == '__main__':
    main()
