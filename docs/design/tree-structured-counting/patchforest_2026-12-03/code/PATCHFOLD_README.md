# PatchFold executable

`patchfold.py` implements the **path specialization** of the paper: a fixed
ordered baseline and immutable sparse patches. It does not implement the
general tree inference backend or an imported fast algebraic algorithm.

Run the independent exact checks from this directory with:

```sh
python3 test_patchfold.py
```

They write `../verification/patchfold_results.json`,
`patchfold_base_scaling.csv`, and `patchfold_support_scaling.csv`. Python 3.10
or newer and the standard library suffice. Running `python3 patchfold.py`
prints a small string-concatenation example.

## Interface

```python
from patchfold import PatchFold

index = PatchFold(baseline, combine, identity)
v0 = index.empty()
v1 = index.set(v0, position, new_value)
v2 = index.fork(v1)
v3 = index.restore(v2, position)
total = index.fold(v1)
part = index.range_fold(v1, left, right)
v4 = index.restore_interval(v1, left, right)
v5 = index.copy_interval(destination=v4, source=v1, left=left, right=right)
```

All intervals are half-open. `combine` must be associative with two-sided
`identity`. Values must be immutable. Equality to the baseline is exact by
default; a custom `equal` callback can be supplied. Calling `set` with the
baseline value deletes the patch, so `version.support_size` counts current
differences rather than the number of past changes. `version.height` exposes
the current AVL height for the structural experiments.

An interval copy assigns **every** source value in that interval. Source
positions with no patch restore the corresponding destination positions to
the shared baseline. Both versions must belong to this same `PatchFold`
instance; a different baseline is rejected. Copying across versions never
changes either input version.

`patches(version)` enumerates all actual changes in order and costs O(k).
`materialize(version)` explicitly writes all n values and costs O(n+k).
Neither is used by the fast operations.

## Construction and bounds

The baseline disjoint sparse table uses O(n log(n+2)) monoid operations and
cells, and answers a baseline interval fold with at most one monoid
multiplication. The persistent AVL tree contains only patched coordinates.
Each node stores its first and last coordinate and the complete product
between them, with unmodified gaps supplied by the baseline oracle.

For unit-cost monoid operations and equality:

| Operation | Time | Fresh AVL nodes |
| --- | --- | --- |
| Empty version, fork, cached complete fold | O(1) | 0 |
| Set or restore one coordinate | O(log(k+2)) | O(log(k+2)) |
| Fold an arbitrary interval | O(log(k+2)) | 0 |
| Restore an interval | O(log(k+2)) | O(log(k+2)) |
| Copy an interval from version with k' patches | O(log(k+k'+2)) | O(log(k+k'+2)) |

The cost of interval restoration and copying does not include enumerating
the changed coordinates. AVL split and join retain the middle subtrees by
reference. If each monoid value occupies d-squared scalar cells, each new
summary has that payload cost; the number of new structural nodes stays as
above. Python automatically manages memory; the asymptotic construction
bounds exclude reclamation of histories the caller discards.

The whole-version fold is cached in the immutable version handle, so reading
it performs no monoid multiplication. No inverse or division is used. The
modular matrix tests include zero and rank-one factors.

## Verification evidence

The completed run checks 311,292 exact matrix equalities and 4,025 structural
AVL invariants. It includes 13,244 baseline intervals, 729 terminal sparse
patterns on a six-position baseline, 1,120 exhaustive interval operations,
3,500 random branching operations with 3,501 retained versions, 1,542
adversarial insertion/deletion states, and eight rejected invalid requests.
The numerical oracle materializes each array and multiplies its matrices
strictly left to right, independently of the sparse table and tree summaries.

For the same 208-operation logical transcript at peak support 16, all four
baseline lengths 256, 1,024, 4,096, and 16,384 use exactly 989 baseline
queries, 2,724 monoid operations, and 515 allocated AVL nodes. Peak AVL
height is 5 throughout. Preprocessing is excluded from these counts.

At baseline length 16,384 and support 4,096, restoring an interval containing
1,365 patches allocates 31 AVL nodes. Copying an interval containing 1,365
patches from a version with different patch coordinates allocates 63 nodes.
These are exact structural measurements, not wall-clock speed claims or
evidence about the general-tree implementation.
