# Elastic interval map

A persistent set of intervals on a coordinate line that can itself be edited.
Opening or closing a gap in the line costs O(log n) no matter how many stored
intervals straddle the edit position; stabbing and overlap queries cost
O(log n + k).

    paper/elastic-interval-map.pdf     the paper
    paper/elastic-interval-map.tex     its source (builds with pdflatex, twice)
    paper/eim_experiments.png          measurement figure used by the paper
    elastic/om.py                      order-maintenance arena
    elastic/pst.py                     gap-encoded, rank-balanced, persistent priority search tree
    elastic/eim.py                     ElasticIntervalMap (the public type)
    elastic/model.py                   brute-force reference model
    elastic/baseline.py                lazy-offset augmented tree (the editor design), for comparison
    tests/test_eim.py                  differential tests, persistence and branching included
    tests/mutation_check.py            seeded-defect check of the tests themselves
    bench/experiments.py               the measurements reported in the paper
    bench/make_figure.py               draws the figure from the CSVs
    bench/results/*.csv                the measured numbers

Python 3.8+; the library itself has no dependencies. The figure script needs
matplotlib.

## Use

```python
from elastic.eim import ElasticIntervalMap

m0 = ElasticIntervalMap.empty()
m1, a = m0.insert(2, 9, "A")          # returns (new version, handle)
m2, c = m1.insert(4, 12, "C")
m3, d = m2.insert(7, 8, "D")

m4 = m3.insert_gap(6, 4)              # open a gap of width 4 before position 6
m4.endpoints(a)                       # (2, 13)   A straddled the edit and grew
m4.endpoints(d)                       # (11, 12)  D lay beyond it and moved
m3.endpoints(a)                       # (2, 9)    the old version is untouched

[(iv.value, lo, hi) for iv, lo, hi in m4.stab(12)]    # A, C and D contain 12
m4.count_stab(12)                     # 3
m5 = m4.delete_gap(3, 6)              # remove the stretch [3, 9] of the line
m6 = m5.remove(c)
```

`insert_gap(p, d, mode)` takes `mode="before"` (endpoints at `p` move),
`"after"` (they stay) or `"inside"` (highs at `p` move, lows stay).

## Check

```
python tests/test_eim.py           # about 8 s
python tests/mutation_check.py     # 12 of 13 seeded defects caught; the 13th is an equivalent mutant
python bench/experiments.py bench/results     # about 75 s; rewrites the CSVs
python bench/make_figure.py bench/results paper/eim_experiments.png
```

## Bounds, and where they stop

| operation | cost |
| --- | --- |
| `insert`, `remove` | O(log n) tree work + one arena insertion per endpoint |
| `endpoints` | O(log n) |
| `insert_gap`, `delete_gap` | O(log n) worst case, independent of straddlers |
| `stab`, `overlap` | O(log n + k) with one endpoint; both endpoints by an O(k) expected join |
| `count_stab` | O(log n) |
| every update | O(log n) new nodes; no node is ever modified |

The tree bounds are worst-case. The arena shipped here (`om.py`) is the simple
tag-range relabelling scheme: O(log M) label writes per insertion amortized,
Theta(M) for the worst single insertion. A worst-case O(1) order-maintenance
structure can replace it without touching the rest. The arena is shared,
mutable and never shrinks; a multi-threaded port has to guard relabelling.
Section 8 of the paper lists the remaining limitations.
