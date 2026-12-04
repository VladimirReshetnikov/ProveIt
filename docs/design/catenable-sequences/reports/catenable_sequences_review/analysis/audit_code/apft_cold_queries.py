"""Independent audit: memo-forcing allocation and cold concat depth in APFT.

This does not change upstream source. Constructors are counted in memory.
Run: python3 analysis/audit_code/apft_cold_queries.py [--source-root sources]
"""
from __future__ import annotations
import argparse
import collections
import json
from pathlib import Path
import sys

parser = argparse.ArgumentParser()
parser.add_argument('--source-root', type=Path,
                    default=Path(__file__).resolve().parents[2] / 'sources')
args = parser.parse_args()
sys.path.insert(0, str(args.source_root / 'acted_persistent_finger_tree' / 'src'))
import apft

counts = collections.Counter()
for name in ('_Node', '_MemoCell', '_TaggedThunk', '_Deep', '_Single'):
    cls = getattr(apft, name)
    original = cls.__init__
    def counted(self, *a, _name=name, _original=original, **kw):
        counts[_name] += 1
        _original(self, *a, **kw)
    cls.__init__ = counted

def result_counts():
    return {'tree_nodes': sum(counts[k] for k in ('_Node', '_Deep', '_Single')),
            'all_counted_records': sum(counts.values()), 'by_type': dict(counts)}

alg = apft.IntAffineAssignSumMinMaxAlgebra()
rows = []
for size in (8, 32, 128, 512, 2048, 8192):
    left = apft.ActedPersistentFingerTree.from_iterable(alg, range(size))
    right = apft.ActedPersistentFingerTree.from_iterable(alg, range(size))
    # Warm operand shape cells, but do not force the fresh concatenation.
    assert left.to_list() == list(range(size))
    assert right.to_list() == list(range(size))
    joined = left.concat(right)
    counts.clear()
    assert joined.get(size) == 0
    cold = result_counts()
    counts.clear()
    assert joined.get(size) == 0
    warm = result_counts()
    joined = left.concat(right)
    counts.clear()
    assert joined.query_range(size, size + 1) == (0, 0, 0)
    ranged = result_counts()
    rows.append({'operand_length': size, 'cold_get': cold,
                 'warm_get': warm, 'cold_singleton_range': ranged})

chains = []
for blocks in (16, 32, 64, 128, 256, 512):
    part = apft.ActedPersistentFingerTree.from_iterable(alg, [0, 1])
    joined = apft.ActedPersistentFingerTree.empty(alg)
    for _ in range(blocks):
        joined = joined.concat(part)
    counts.clear()
    try:
        observed = joined.get(1)
        assert observed == 1
        status = 'ok'
    except RecursionError:
        status = 'RecursionError'
    chains.append({'two_element_blocks': blocks, 'logical_length': 2*blocks,
                   'query_index': 1, 'status': status, **result_counts()})

print(json.dumps({'python': sys.version, 'fresh_concat_queries': rows,
                  'cold_concat_chains': chains}, indent=2))
