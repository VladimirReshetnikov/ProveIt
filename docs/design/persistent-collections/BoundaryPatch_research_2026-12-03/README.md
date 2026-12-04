# BoundaryPatch

**Persistent bulk edits with exact dirty runs against a fixed reference.**

Read `paper/BoundaryPatch.pdf`. The LaTeX entry point is `paper/paper.tex`, with
`construction.tex`, `evaluation.tex`, and `references.tex` alongside it.

## Main result

A fixed-length array supports literal range painting, restoration to a fixed
reference, and aligned range copying from any retained version in deterministic
O(log(n+2)) time and fresh tree nodes. It continuously maintains exact mismatch
count, rank/select, dirty-run count, and output-optimal O(r+1) reporting of the r
maximal dirty runs. Any retained version can be queried or edited again.

A prepared literal makes whole-array paint O(1); whole restoration and whole
aligned copy are also O(1). Resolving an arbitrary raw literal in the sorted
palette costs O(log(sigma+2)); the dense integer-ID mode uses direct lookup.

The key accounting identity is

    sum_c number_of_boundaries([B[i] != c]) = 2(q - 1) <= 2(n - 1),

for a nonempty reference B with q constant runs. The total pool of all literal
mismatch templates therefore occupies linear space. An edit imports a shared
interior tree and repairs at most its two seams.

## Exact scope and comparisons

The contribution is the combined bulk-edit and maintained-run interface, built
from established persistence, interval-encoding, rank/select, and split/join
techniques. The paper compares it with the point-edit adapter for Durable7's
RunDeltaVector, unindexed arrays, and explicit eager run indexes. It does not
claim worldwide priority, a universal lower bound, or superiority over all
possible indexed representations. AffineMerge and PatchFold are discussed as
adjacent designs with different operations and tradeoffs.

- One immutable baseline and fixed coordinates per version family.
- Copy is at the same coordinates and requires the same baseline object.
- No constant-time adoption of a new baseline. `rebase()` materializes and
  recompiles a distinct family, O(n log(n+2)) in the prototype.
- No general affine updates, insertion/deletion, unaligned copy, or general
  three-way merge. Individual dirty masks do not compare arbitrary versions.
- The main theorem and executable are unconditional. Weighted mismatch mass and
  general precompiled predicates are proved extensions, not shipped backends.
- Counts concern logical operations and allocations, excluding separate
  reclamation. The code has not been formally verified in Lean/Rocq or ported
  into Durable7.

## Use the prototype

Python 3.10+ and the standard library suffice. Run:

    python3 example.py
    python3 reproduce.py

To import in another program, add this archive's `src` directory to Python's
module path, then use:

    from boundarypatch import Baseline
    base = Baseline.build([0, 1, 0, 1], alphabet_size=2)
    clean = base.initial()
    paint_zero = base.paint_token(0)
    edited = clean.paint_with(0, 4, paint_zero)
    assert list(edited.dirty_runs()) == [(1, 2), (3, 4)]
    restored = edited.restore(1, 3)
    copied = restored.copy_from(clean, 3, 4)
    assert copied.dirty_count == 0

All ranges are half-open; all selection ranks are zero-based. General integer
labels use `Baseline.build(values)`, a deterministic sorted palette. A declared
dense alphabet of size S uses O(n+S) compilation time/space; choose S=O(n+1) for
the linear static bound. Ordinary palettes have at most n distinct labels.

## Operations

| Operation | Bound |
| --- | --- |
| Paint, restore, aligned copy of a proper interval | O(log(n+2)) worst case |
| Whole paint with prepared token / whole restore / whole copy | O(1) |
| Fork | O(1) |
| Point current-value read | O(log(n+2)) |
| Whole mismatch count / dirty-run count | O(1) |
| Mismatch membership/rank/select; dirty-run select | O(log(r+2)) |
| Full dirty-run reporting | Theta(r+1) |
| Clipped-run reporting | O(log(r+2)+r_interval) |
| Materialize | Theta(n+1) |
| Retained storage for U ordinary edits in one baseline family | O(n+U log(n+2)) |

## Validation delivered

All 11 validation groups pass. Coverage includes:

- 511 bit masks of lengths 0 through 8.
- 21,504 exhaustive length-five source/target/interval mask copies.
- 2,500 branching mask copies and 2,200 persistent ordered-set edits.
- All 31 binary references of lengths 0 through 4 and their 1,555 ternary
  current states: 65,505 interval paints and 21,835 interval restorations.
- 6,000 full-structure edits from arbitrary retained parents and copy sources,
  with all retained versions checked again.
- 55 operation-count cases over n=256 through n=262,144, each verified against
  an independent dense-array oracle after counters are frozen.

At n=262,144, painting 157,283 positions creates 78,642 dirty runs with 72 new
AVL nodes and 31 new mixed payload nodes. Whole paint shares a 262,143-boundary
mask with zero new tree nodes. These exclude constant-size wrappers and are
structural counts, not wall-clock speedup measurements or a benchmark of Durable7.

The final audit also corrected recursive generator delegation in materialization:
the implementation now uses an explicit DFS stack so full output is linear even
for a fully fragmented payload tree.

## Reproduction and paper build

    python3 reproduce.py
    python3 experiments/plot_scaling.py

The first command runs the tests, example, and all 55 counted cases, writes a
reproduction log and JSON summary, and exits nonzero on failure. Plot generation
needs Matplotlib; the PDF/PNG plots are already supplied.

To rebuild the paper with Tectonic:

    cd paper
    tectonic --keep-logs paper.tex

The resulting `paper.pdf` can be renamed to `BoundaryPatch.pdf`. Alternatively,
with a working TeX Live installation:

    pdflatex -interaction=nonstopmode -halt-on-error -jobname=BoundaryPatch paper.tex
    pdflatex -interaction=nonstopmode -halt-on-error -jobname=BoundaryPatch paper.tex

The delivered PDF was built with Tectonic. No network access is used by the
Python implementation, tests, or experiments.

## Archive map

- `paper/`: LaTeX sources and compiled PDF.
- `src/`: complete reference data structure.
- `tests/`: exhaustive and randomized differential checks.
- `experiments/`, `results/`, `figures/`: reproducible structural evidence.
- `verification/`: independent proof/prior-art reviews and final resolutions.
- `CLAIMS.md`: theorem-to-code mapping and scope.
- `SOURCES.json`: pinned repository references and primary literature.
- `SHA256SUMS`: hashes of the delivered files, excluding itself.

