#!/usr/bin/env python3
"""A small branching example and an exact enormous symbolic example."""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from splicetrace import History, PairIndex, compile_bridge, compare_versions

history=History(12)
a=history.reverse(history.root,2,8)
b=history.transpose(history.root,1,5,10)
bridge=compile_bridge(a,b)
index=PairIndex(bridge.runs,bridge.n)
assert index.metrics()=={"kendall":17,"lcs_length":6,"ulam_distance":6,
                         "footrule":24,"squared_displacement":88,
                         "hamming":8,"max_abs_displacement":5}
print(json.dumps({"example":"two branches on 12 records",
                  "history_edges":bridge.history_edges,
                  "runs":[{"start":r.start,"length":r.length,"step":r.step} for r in bridge.runs],
                  "metrics":index.metrics(),
                  "lcs_B_intervals":index.lcs_witness,
                  "signed_median_lower":index.signed_displacements.kth(5),
                  "absolute_p95_nearest_rank":index.absolute_displacements.kth(11),
                  "top6_overlap":index.prefix_overlap(6),
                  "top6_entering":index.topk_replacements(6)},indent=2))

n=10**18
huge=History(n)
reversed_version=huge.reverse(huge.root,0,n)
answer=compare_versions(huge.root,reversed_version)
assert answer.index.kendall==n*(n-1)//2
assert answer.index.squared_displacement==n*(n*n-1)//3
print(json.dumps({"example":"symbolic whole reversal",
                  "n":n,"method":answer.method,
                  "runs":len(answer.index.runs),
                  "metrics":answer.index.metrics(),
                  "absolute_lower_median":answer.index.absolute_displacements.kth((n-1)//2)},indent=2))
