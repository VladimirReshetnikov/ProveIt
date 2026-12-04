# AffineMerge

**Fast semantic merging of persistent numerical arrays.**

This research package includes the paper in `paper.tex` and `paper.pdf`, a
working exact-rational Python prototype, independent correctness tests, and
reproducible structural measurements. It was prepared for Vladimir
Reshetnikov on 3 December 2026.

## Result

An array family shares one immutable reference array, called the **anchor**.
A positional region is an affine function of the anchor values, with finitely
many exceptional *values*. For example, `2*x except 0 -> 1` describes every
zero occurrence in a region with one dictionary entry, however scattered
those zeros are.

Three-way merging preserves this representation. On one common region the
result introduces at most **one** new exceptional value; the conflict mask
introduces at most **three**. If `P` is the common positional-region count and
`E` is the sum of input exception counts **with multiplicity across those
regions**, merge construction and exact conflict counting take
`O((P+E) log(n+1))` time and `O(P+E)` fresh space after anchor preprocessing.

The paper proves an exact asymptotic separation. For
`A = [0,2,0,3,...,0,m+1]`, base `A`, left `2*A`, and right `A+1`, the
left-completed result is `2*x except 0 -> 1`. It requires exactly `m=n/2`
contiguous regions in any representation that permits only an ordinary
affine map of the anchor per region. AffineMerge uses one region and one
exception, and constructs the result and conflict count in `O(log n)` time.
This is a comparison against the stated representation class, not a lower
bound for every possible data structure.

## Quick start

Python 3.11 or later; no runtime dependency outside the standard library.

```python
import sys
sys.path.insert(0, "src")
from affinemerge import Arena

arena = Arena([0, 2, 0, 3, 0, 4, 0, 5])
base = arena.initial
left = base.affine(0, 8, 2, 0)       # y <- 2*y
right = base.affine(0, 8, 1, 1)      # y <- y+1
result = arena.merge(base, left, right)

assert result.version.materialize() == [1, 4, 1, 6, 1, 8, 1, 10]
assert result.conflicts.total == 4
assert result.conflicts.select(0) == 1
assert result.conflicts.rank(6) == 3 # conflicts at indices < 6
assert list(result.conflicts.report()) == [1, 3, 5, 7]
assert base.materialize() == [0, 2, 0, 3, 0, 4, 0, 5]

# The merged result is a normal retained version and can be edited again.
next_version = result.version.assign(3, 99)

# Preserve zero as a sentinel while calibrating all other current values.
calibrated = base.guarded_affine(0, 8, sentinel=0, a=2, b=1)
assert calibrated.materialize() == [0, 5, 0, 7, 0, 9, 0, 11]
```

`result.version` chooses the left value at genuine conflicts. It is a
**left-completed provisional result**, paired with the exact conflict index.
Inspect that index before treating a conflicted result as reconciled.

## API and costs

All intervals are half-open and all positions and conflict ranks are
zero-based. All versions in one operation must share the same `Arena`
object. Inputs are exact `int` or `fractions.Fraction`; floats are rejected.
The prototype requires `n >= 1`, and permits empty intervals.

| Operation | Contract | Arithmetic/comparison time |
| --- | --- | --- |
| `Arena(anchor)` | Build one fixed coordinate family | `O(n log(n+1))` time, `O(n)` space |
| `version.branch()` | Retain the same immutable snapshot | `O(1)` |
| `version.get(i)` | Read one value | `O(log(r+1)+log(e_i+2))` |
| `version.affine(l,r,a,b)` | Replace current `y` by `a*y+b` | `O(log(r+1))`; whole array `O(1)` |
| `version.assign(i,x)` | Point assignment | `O(log(r+1))` |
| `version.copy_range(source,l,r)` | Copy `[l,r)` to those same coordinates | `O(log(r_source+r_target+2))` |
| `arena.merge(base,left,right)` | Construct a version and exact conflict index | `O((P+E) log(n+1))` |
| `conflicts.total` | Count all conflicts | `O(1)` after merge |
| `conflicts.contains(i)` | Test conflict membership | `O(log(P+1)+log(s_i+2))` |
| `conflicts.rank(t)` | Count conflicts with index `<t` | `O(log(P+1)+s_i log(n+1))` |
| `conflicts.select(k)` | Find the `k`-th conflict | `O(log(P+1)+s_j log^2(n+1))` |
| `version.guarded_affine(l,r,sentinel,a,b,replacement=None)` | If current `y==sentinel`, use `replacement`; otherwise `a*y+b`. Default replacement preserves the sentinel. | `O(log(r+1)+(r_I+E_I) log(n+1))` |

Here `r` is the actual number of positional leaves, `e_i` the selected
descriptor's stored exception count, and `s_i` the selected conflict region's
deviation count. `r_I,E_I` count the descriptors and their exceptions touched
by a guarded transformation. Splitting and ordinary affine updates share
exception dictionaries without scanning them. A zero ordinary multiplier
collapses its range to a constant; a zero **guarded** multiplier need not.

`materialize()` explicitly expands an array. `report()` uses repeated select
and pays for the number of reported conflicts. Neither operation is included
in the compact-merge bound. `validate()` checks the tree invariants.

The merge base can be a previous merge or any other version over the same
anchor. It need not be the anchor version. The caller supplies the base;
ancestry/LCA discovery is outside this interface.

## Reproduction

From this directory:

```sh
python3 -m unittest discover -s tests -v
python3 benchmarks.py
python3 make_figures.py
tectonic -X compile paper.tex --keep-logs --keep-intermediates
```

Alternatively, on a complete TeX Live installation:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Figure generation requires Matplotlib; tests and benchmarks do not. `make`
provides equivalent targets. The delivered PDF is compiled from the included
LaTeX source; the figures and table are generated from recorded JSON results.

### Recorded validation

All 15 independent dense-oracle tests pass. The suite includes 729 exhaustive
affine triples, 1,600 branching operations and 1,601 retained snapshots, and
another trace of 400 guarded transformations, 100 merges and 80 range copies,
with 581 retained snapshots. It checks exact rational roots, prior exceptions,
arbitrary supplied merge bases, negative/zero actions, persistence, and AVL
invariants.

The structural experiment contains 29 independently verified merge cases and
320 retained branching-update checks. For `n=256` through `262144`, the main
separation example uses one output region and one exception; occurrence-index
comparisons grow from 31 to 71. It creates one value-tree node and makes two
occurrence queries at every size. These are structural counts, not benchmark
claims against a native library. Preprocessing, operand preparation, compact
merge, materialization and verification are measured separately.

## Contents

- `paper.tex`, `paper.pdf`: complete paper, proofs, comparisons, limitations,
  and further research questions.
- `src/affinemerge.py`: persistent AVL and exact descriptor/mask algorithms.
- `tests/test_affinemerge.py`: independent dense-oracle validation.
- `benchmarks.py`, `make_figures.py`: reproducible measurements and plotting.
- `artifacts/`: JSON/CSV measurements, test logs, validation metadata and the
  generated LaTeX table.
- `figures/`: PDF and PNG structural-work chart.
- `research/`: source audit, exact source manifest, 56-design inventory,
  algebraic note, and independent mathematical review.

## Contribution boundary

The results are unconditional in the exact field-operation model; they do not
use the recently claimed matrix multiplication results in ProveIt. Rational
bit costs are additional. `P` and `E` can grow under adversarial histories,
and merging is not uniformly sublinear for all versions.

The contract assumes a fixed shared anchor and fixed coordinates; it does not
include arbitrary-offset splicing, insertions/deletions, cheap reanchoring,
or fast general range sums. It does not claim a new persistence mechanism,
automatic resolution of incompatible edits, or a CRDT convergence theorem.
The reviewed prior work is explicitly credited. Historical novelty and
universal optimality are not certified by the scoped literature search.

No changes to either GitHub repository are part of this standalone package.
