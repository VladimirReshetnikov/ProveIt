# Turnover reference implementation

Python 3.10 or later; standard library only. The main implementation uses
immutable AVL nodes, exact rational affine tags, and stable integer keys.
It also accepts score objects implementing exact ordered arithmetic, as
used by the companion lazy random-bit exponential sampler.

## Run from the package directory

```bash
python3 code/test_turnover.py
python3 code/test_exact_sampling.py
python3 code/experiment.py
python3 code/approximate_sampling_demo.py
```

The first and third commands write results into `results/`. The core suite
uses independent materialized dictionary and sorting oracles, exact
fractions, structural AVL checks, and branching snapshots. The experiment
reports deterministic operation counters, with initialization and later
verification excluded. Its comparator columns refer to an explicit
record-by-record updater and a full selection rebuild; they are not lower
bounds for all competing structures.

For a combined test run without rewriting summaries:

```bash
python3 -m unittest discover -s code -p 'test_*.py' -v
```

## Basic API

```python
from fractions import Fraction
from turnover import TurnoverIndex, RangeAffine, Assign

base = TurnoverIndex.build({0: 5, 1: 1, 2: 9, 3: 3, 4: 8}, k=2)
result = base.transaction([
    RangeAffine(2, 5, Fraction(1, 2), -2),
    Assign(0, -1),
])
new = result.version
print(list(new.selected_items()))       # (key, score), ordered by key
print(result.entered, result.exited)     # final changes, not intermediate ones
print(result.stats.to_dict())
assert base.materialize() == {0: 5, 1: 1, 2: 9, 3: 3, 4: 8}
```

The integer-key universe and selected cardinality `k` are fixed after
construction. A `Version` is its own snapshot: `fork()` returns the same
immutable object. Any prior version can receive new transactions. There
are no insertion/deletion or cardinality-resize operations in this prototype.

Operations are sequential within one atomic transaction:

* `RangeAffine(lo, hi, a, b)` transforms scores at keys in `[lo, hi)`.
* `AllAffine(a, b)` transforms every score using only root tags.
* `Assign(key, score)` sets an existing item's score.

Affine slopes must be **strictly positive**. A non-strict map can collapse
different scores and reverse their stable-key tie order, invalidating
cached winners. Scores are ordered by `(score, key)` throughout.
Numeric float scores and coefficients are rejected. The sample demo rounds
floating exponentials into rational values explicitly and labels that
sampling approximation; exact-rational index operations do not make the
underlying rounded exponential generator exact.

Convenience methods `affine`, `assign`, and `transform_all` return the same
`UpdateResult` record as `transaction`. `selected_handle()` returns an
immutable root pointer in constant time. `iter_items(handle)` enumerates
any saved tree handle in key order. `selected_at(rank)` selects by **key
rank within the selected set**, not by score. `selected_rank(key)` counts
selected keys smaller than the supplied key. `contains_selected` and
`get` search without allocation. `materialize` and `check_invariants` are
materializing diagnostic operations and are excluded from fast-operation bounds.

## Repair and counters

The default transaction delays all membership repair until the final scores
are known. It then swaps selected maximum with outside minimum. It makes
exactly `D = len(result.entered) = len(result.exited)` swaps. Each ID occurs
at most once in each list. List order is unspecified.

Use `transaction(operations, dense_fallback=True)` for the optional dense
safeguard. After about `n/log2(n+2)` sparse swaps, if a violation remains,
it discards partial repair and reads the retained pre-repair transformed
roots. It merges their key-ordered enumerations, finds the new score
threshold using deterministic median-of-medians selection, filters and
builds balanced trees in linear work. Only constant-size groups of at most
five priorities are sorted by this fallback. It does not call a full score
sort. The resulting repair cost is

`O(1 + min(D log(n+2), n))`

priority and structural operations. In this mode `stats.swaps` counts only
the sparse exchanges attempted before rebuilding; the returned ID lists
still equal the complete final changes. `dense_rebuilds`, `dense_items`,
and `dense_selection_comparisons` report the fallback work separately.

`node_visits` counts nodes inspected by searches, range recursion, keyed
updates, and dense enumeration. `allocated_nodes` includes copied nodes,
tagged roots, rotation nodes, and all attempted repair allocations.
`tagged_nodes` counts lazy applications. Construction costs are not included
in transaction counters. Initial construction deliberately uses full
sorting, taking `O(n log n)` comparisons; the linear fallback does not.
Construction validates duplicates by adjacent comparisons after sorting,
and partitions by sorted rank, using no hash table or hash set. Its worst-case
bound therefore does not assume well-distributed hashes of integer keys.

The implementation's bounds count arithmetic and priority comparisons.
They do not claim constant-time arbitrary-precision rational arithmetic,
exact exponential comparison, output enumeration, or garbage collection.
The exact-sampling module keeps random-bit/refinement statistics separately.

## Files

* `turnover.py`: persistent index and optional linear dense repair.
* `test_turnover.py`: independent exact-oracle tests and stored summary.
* `experiment.py`: reproducible structural-count CSV.
* `exact_sampling.py`, `test_exact_sampling.py`: companion exact random-bit
  exponential-clock application and its tests.
* `approximate_sampling_demo.py`: small pedagogical finite-float sampling
  example, clearly separated from the exact sampler.
