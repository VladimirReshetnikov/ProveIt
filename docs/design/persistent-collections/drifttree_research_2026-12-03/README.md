# DriftTree

**Exact persistent numerical arrays whose comparison, blending, and selection
costs depend on curvature disagreements between the current values.**

Read [`paper/drifttree.pdf`](paper/drifttree.pdf) for the full construction,
proofs, literature comparison, and further research questions. Its editable
LaTeX source is `paper/drifttree.tex`, with two included `.tex` sections.

## The result

For an array `x[0:n]`, DriftTree stores the initial value, initial slope, and an
exactly interned binary tree of

```
curvature[i] = x[i] - 2*x[i-1] + x[i-2]      (i >= 2).
```

Let `k` be the number of coordinates where two versions' curvatures differ.
Define `F(n,0)=1`, `F(n,k)=1+k*log2(1+n/k)` for positive `k`, and
`G(n,k)=1+(k+1)*log2(1+n/(k+1))`.

| Operation | Structural work |
| --- | --- |
| Fork, whole-array addition of `a+b*i` | `O(1)` |
| Exact equality or equality modulo one affine positional trend | `O(1)` |
| Point read, range sum, range squared sum | `O(log(n+1))` |
| Whole-array sum and squared sum | `O(1)` |
| Range trend addition, affine painting, point assignment, aligned copy | `O(log(n+1))` |
| Exact affine-drift certificate, Hamming/L1/squared-L2/L-infinity statistics, inner product | `O(F(n,k))` |
| Blend `(1-t)*A+t*B` | `O(F(n,k))` |
| Pointwise min/max | `O(G(n,k))` |
| Exact three-way merge | `O(G(n,K))`, for the union of branch/base curvature disagreements |

Queries that traverse existing nodes are deterministic. Updates and output
construction use exact canonical interning; an expected-amortized-constant-cost
dictionary gives the corresponding expected amortized time. These are structural
and scalar-operation bounds, not arbitrary-precision bit-time bounds. Python's
built-in dictionary is used as a transparent reference implementation, not as
a proof of adversary-resistant expected lookup cost.

The distinction is visible in `A[i]=i*i` and `B[i]=i*i+i+1`: every value differs,
but all second differences agree. After construction, the complete difference
and numerical statistics take constant structural work. Ordinary equality-only
pruning on canonical raw-value trees visits all the leaves on this family.
The paper proves this scoped comparison, not a lower bound for all possible
trend-aware or symbolic data structures.

## Run the code

Python **3.10 or later** is sufficient for the data structure, tests, example,
and experiments. They have no third-party dependencies.

```bash
python3 src/test_drifttree.py
python3 src/example.py
python3 src/experiments.py --output results
```

The experiment takes several seconds and writes reproducible CSV and JSON
counts. Building and validating the input arrays is deliberately outside each
operation's recorded work. These are **not wall-clock benchmarks of Durable7**.

To import from another Python program, put the archive's `src` directory on
`sys.path`, or copy `src/drifttree.py` next to that program:

```python
from fractions import Fraction
from drifttree import DriftArena

arena = DriftArena(6)
base = arena.from_values([8, -3, 11, 4, 0, 7])
scenario = base.add_trend(10, -2)           # add 10 - 2*i
edited = scenario.add_affine(1, 5, 3, 1)   # add 3 + i on [1,5)
copied = edited.copy_from(base, 2, 4)      # same-position copy

stats = base.difference_statistics(copied)
blend = base.blend(copied, Fraction(1, 3))
minimum = base.pointwise_min(copied)
merge = arena.merge(base, scenario, copied, conflict="base")

assert base.to_list() == [8, -3, 11, 4, 0, 7]
print(stats, merge.conflicts)
```

`affine_diff(other)` describes **other minus self** as `AffinePiece` records
with `intercept + slope*i` on half-open intervals. Its spans follow curvature
events; they are not claimed to be a minimum-size affine segmentation.

`difference_statistics` returns the number of unequal coordinates, signed sum
of differences, sum of absolute differences, squared distance, and maximum
absolute difference. `dot` gives the exact inner product.

`arena.affine_combine(sources, weights)` requires weights summing exactly to
one. For example, weights `[-1, 1, 1]` on `[base, left, right]` implement additive
reconciliation. Plain `A+B` is deliberately not advertised with this bound.

`arena.merge` applies exact per-coordinate three-way semantics. A coordinate
conflicts when both inputs differ from the base and from each other. On conflict,
the default keeps the base value; explicit policies `left` and `right` are also
available. The return value includes a normal editable version, coalesced
conflict intervals, and an exact conflict count.

## What was verified

The eight recorded test groups include:

- All interval endpoint pairs for lengths zero through nine, with rational
  values, padding, copying, painting, and cancellation.
- 1,280 randomized edits starting at arbitrary retained historical versions.
- Independently reconstructed affine-related inputs and canceled histories.
- A test forcing every interning key into one hash bucket.
- 360 min/max-and-merge scenarios, with all three conflict policies.
- 150 batch-selection scenarios and structural-count checks.
- Exact sums, squared sums, inner products, and pair statistics against lists.

The example also checks a three-input affine combination against a direct
array calculation. `results/test_report.txt`, `results/example_report.json`,
and `results/work_counts.{csv,json}` retain the outputs. `PROOF_AUDIT.md` records
the internal adversarial mathematical review. No external peer review or
proof-assistant verification is claimed.

## Important scope

- Comparisons require the **same canonical arena**. Independently built arrays
  are supported inside that arena; foreign IDs are not portable certificates.
- Length and coordinate alignment are fixed. There is no promised concatenation,
  insertion, coordinate shift, or arbitrary-offset splice operation.
- Values must be exact integers or `fractions.Fraction`, not floating point.
  Large numerators and denominators have additional arithmetic cost.
- `k` counts unequal second differences, not unequal values or dirty intervals.
  A single dirty interval can still have `k=Theta(n)`.
- The arena retains its nodes. It has no automatic reclamation of unreachable
  canonical nodes. Versions and nodes are immutable; the arena is mutable.
- Canonical interning, finite differences, decision diagrams, and persistent
  merging are prior art. The paper proposes their specialized integration with
  a curvature-sensitive array API and explicit bounds. Priority is not settled.

## Rebuild the paper and figures

The checked-in figures already suffice to rebuild the paper. With Tectonic:

```bash
cd paper
tectonic drifttree.tex
```

Alternatively, run `pdflatex drifttree.tex` twice in `paper/` using a normal
TeX Live installation. The source uses common LaTeX packages and an inline
bibliography; no BibTeX database is required.

To regenerate the vector figures, install matplotlib and NumPy, then run
`python3 src/make_figures.py` from the package root. Only this optional plot
script needs third-party packages. All paths are relative to the archive.

## Archive map

| Path | Contents |
| --- | --- |
| `paper/` | Compiled paper and all LaTeX inputs |
| `src/` | Reference implementation, tests, example, experiments, plotting |
| `results/` | Passing test log, example output, raw structural-count data |
| `figures/` | Vector PDF and PNG versions of the two paper figures |
| `SOURCES.md` | Exact repository snapshots, primary literature, review scope |
| `PROOF_AUDIT.md` | Assumptions, corrected pitfalls, final internal review |
| `MANIFEST.sha256` | SHA-256 hashes for the distributed files |

Prepared December 3, 2026.
