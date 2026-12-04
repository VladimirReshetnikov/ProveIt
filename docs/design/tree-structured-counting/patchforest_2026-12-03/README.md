# PatchForest: Persistent Inference from Live Changes

Research paper prepared for Vladimir Reshetnikov, 3 December 2026.

Read **paper.pdf**. The LaTeX entry point is **paper.tex**, with its section
files alongside it. The archive also includes two executable data-structure
components, independent exact checks, operation-count data, a vector figure,
and a pinned source manifest.

## Main result

PatchForest adds full persistence to a sparse exact tree-inference index.
For a fixed number of states, a version with `k` factors currently different
from one immutable base supports:

| Operation | Deterministic worst-case cost |
| --- | --- |
| Fork any historical version | O(1) |
| Replace or restore a factor | O(log²(k+2)) |
| One- or two-site unnormalized marginal | O(log²(k+2)) |
| Read partition function | O(1) |
| New retained cells per edit | O(log²(k+2)) |

The general dimension-dependent bound is
`O(S(d) + C(d) log(k+2) + log²(k+2))`, where `C(d)` bounds matrix
multiplication, rank factorization and inversion, and
`S(d) = sum(C(r), r=1..d)`. Fresh retained space is
`O(d² log(k+2) + log²(k+2))`. The fixed-base field index uses
`O(n S(d))` construction time and `O(n d³)` shared cells.

For `k = polylog(n)`, this improves a full-tree persistent contraction's
`O(log n)` online bound to `O((log log n)²)`. It does not dominate that
comparator for dense changes. It also replaces copying an edited sparse
scenario, which costs linear time in its support, by constant-time forks
and polylogarithmic additional state.

The closest catalog design is `sparse_tree_inference`, which supports
independent mutable scenarios and explicitly asks about sharing edited
state across versions. The paper credits that predecessor and proves the
new persistence and memory accounting. It makes a scoped construction
claim, not an unsupported claim of global optimality or exhaustive novelty.

## Complete executable path specialization

`code/patchfold.py` implements **PatchFold**, a sparse persistent overlay
over an arbitrary fixed monoid baseline. It uses an immutable AVL map
containing exactly the current deviations and a disjoint sparse table
for unchanged interval products. It supports noncommutative products,
including singular matrices.

- Point set/restore and interval product: O(log(k+2)).
- Interval restoration: O(log(k+2)), without enumerating removed patches.
- Same-position interval copying from another retained version:
  O(log(k_destination+2) + log(k_source+2)).
- Fork and cached whole-version fold: O(1).

These bounds assume constant-cost monoid operations/equality; the paper
gives the general cost formulation. Baseline preprocessing is
O(n log(n+2)) time/space in monoid units. Both versions of an interval copy
must share the same baseline object and absolute coordinate system.
Copying a source position that equals the baseline erases the destination
patch there. Bulk bounds exclude separately reclaiming discarded histories.

See `code/PATCHFOLD_README.md` for the API. Run the concrete example with:

```sh
python3 code/example.py
```

## Executable scope

| Component | Delivered status |
| --- | --- |
| PatchFold path specialization | Complete executable, exact tests and operation counters |
| Persistent live-memory compiler | Complete executable, cyclic/backpointer/high-in-degree tests |
| Arbitrary-tree virtual contraction | Independent exact semantic verifier |
| Full deterministic worst-case top-tree inference backend | Proved construction using a published interface; full backend adapter not implemented here |
| Optional 9/4 matrix multiplication instantiation | Theoretical arithmetic bound using the accepted web-catalog premise; prototype uses classical small-matrix arithmetic |

The full tree result is a proved data-structure construction. The code does
not pretend that the direct semantic checker realizes its running time.
Exact field arithmetic and address-word costs are distinguished from bit
complexity and floating-point stability in the paper.

## Reproduce all exact checks

Python 3.10+ and its standard library are sufficient:

```sh
python3 reproduce.py
```

This runs:

```sh
python3 code/test_persistent_memory.py
python3 code/test_patchfold.py
python3 code/verify_tree_identity.py
```

The delivered run passes all suites. Highlights:

- 311,292 exact matrix equalities and 4,025 path-tree structural checks.
- 3,501 retained path versions and 3,501 pointer-rich memory versions.
- 840 small tree scenarios checked by exhaustive assignment enumeration.
- 300 larger tree scenarios checked against independent full-tree elimination.
- 3,420 tree partition/marginal tables, including zero-partition cases.
- Six memory tests, including a 4,096-reference hub updated without
  rewriting incoming records.

The same 208-operation transcript at peak support 16 gives identical online
counts for base lengths 256, 1,024, 4,096 and 16,384: 989 baseline queries,
2,724 monoid multiplications, and 515 new AVL nodes. At support 4,096,
restoring an interval with 1,365 patches creates 31 nodes; copying from
different source patch positions creates 63 nodes. These are structural
counts, not wall-clock performance claims.

## Build the paper and figure

With a working TeX Live installation:

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Alternatively:

```sh
tectonic paper.tex
```

The archive includes the compiled PDF and vector figure. To regenerate the
figure from recorded CSV data, install Matplotlib and run:

```sh
python3 code/make_figures.py
```

## Navigation

- `CLAIMS.md`: mapping from claims to proofs, premises and executable scope.
- `sources.json`: exact repository revisions and primary-source URLs.
- `results/`: memory and tree checks, combined reproduction log and summary.
- `verification/`: full path checks, CSV counters, independent review notes.
- `figures/`: exact-data PDF/PNG figure and data-generation script in `code/`.
- `SHA256SUMS`: integrity hashes of the delivered files other than itself.

The source review used ProveIt revision
`e460e19d2be0231a22b9fac89f8d35ca258bc412` and Durable7 revision
`6ca5902dba08d1b8eab5892274f8fcdf875ca73c`. No remote repository changes
are required to reproduce this standalone package.
