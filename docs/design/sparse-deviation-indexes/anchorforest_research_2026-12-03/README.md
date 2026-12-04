# AnchorForest

**Fully persistent forest scenarios whose theoretical online cost depends on
their current changes from a shared base tree.**

Research prepared for Vladimir Reshetnikov, 3 December 2026.

## Main result

Preprocess one fixed connected tree on n named vertices in
O(n log(n+1)) time and space. A retained version may delete original
edges, insert nonbase edges, and change labels, while remaining a forest.
Let k count its **current** deleted, inserted, or relabeled edges.

The paper proves the following deterministic worst-case construction:

| Operation | Time | New cells |
|---|---:|---:|
| Fork a version | O(1) | O(1) handle |
| Link, cut, assign labels, or restore a base edge | O(log²(k+2)) | O(log²(k+2)) |
| Connectivity or directed ordered path product | O(log²(k+2)) | O(log²(k+2)) temporary |
| Read component count | O(1) | O(1) |

Only O(k+1) logical state is reachable from one version, besides shared
preprocessing. A mutable instantiation has O(log(k+2)) edits and queries.
For k = polylog(n), the persistent bound is O((log log n)²).
It is independent of history length and other retained branches.

The word-RAM theorem assumes fixed-size monoid labels, constant-time products,
and equality for automatic label restoration. It permits noncommutative
products and unrelated reverse-direction labels. Exact bit costs for large
numbers are additional.

**Implementation status:** the mathematical construction uses a cited
deterministic worst-case top-tree backend. The delivered forest reference
implements incremental compression and immutable branching, but its backend
traverses the O(k) compressed graph. It is not an implementation or benchmark
of the paper's logarithmic top-tree latency. See [THEOREM_STATUS.md](THEOREM_STATUS.md).

## Files

- paper/anchorforest.tex and paper/anchorforest.pdf: paper with proofs,
  comparisons, research boundaries, and validation.
- paper/references.bib: primary-source bibliography.
- src/anchorforest.py: immutable integer-weighted forest reference.
- src/monoid_oracle.py: general directed monoid path oracle with centroid
  tables and constant-time static LCA.
- src/persistent_memory.py: executable live-record persistence adapter,
  separate from the forest reference backend.
- tests/: randomized branching tests, full-graph comparison oracles,
  noncommutative tests, and independent exhaustive local-refinement checks.
- results/: exact operation counts and verification receipts.
- figures/: PDF and PNG diagrams; make_figures.py regenerates them.
- sources.md: repository snapshots, primary sources, and novelty boundary.
- AUDIT.md: a separate-agent review of the mechanism, proof, and final claims.
- MANIFEST.sha256: checksums for every other file in this archive.
- run_checks.py: reproduce the verification suite.

No third-party source code is vendored. The reference and checks use Python's
standard library; figures additionally use Matplotlib.

## Quick start

From this directory:

~~~python
from src.anchorforest import BaseTree, CycleError

base = BaseTree(6, [
    (0, 1, 3), (1, 2, 5), (2, 3, 7),
    (1, 4, 11), (4, 5, 13),
])
original = base.initial()
failed = original.set_edge(1, 2, None)
repaired = failed.set_edge(3, 5, 2)

assert original.path_sum(0, 3) == 15
assert failed.path_sum(0, 3) is None
assert repaired.path_sum(0, 3) == 29  # 0-1-4-5-3
assert repaired.k == 2
assert repaired.component_count == 1
assert failed.component_count == 2
assert original.fork() is original

# Remove the new link before restoring the old edge, avoiding a cycle.
restored = repaired.set_edge(3, 5, None).set_edge(1, 2, 5)
assert restored.k == 0
assert restored.virtual_size == 1
assert restored.path_sum(0, 3) == 15
~~~

The convenience method set_edge(u,v,weight) inserts or assigns an unordered
edge, and set_edge(u,v,None) deletes it; deleting an absent edge is a no-op.
An insertion that would create a cycle raises CycleError.
Zero and negative integer weights are valid present edges.
None from path_sum means disconnected, while zero can be a valid answer.

query(u,v) returns a path result with operation counters;
path_edges(u,v) returns the explicit oriented original-edge path and pays
for its output length. logical_edges() and assert_invariants() are
expensive diagnostic methods and are outside fast-operation claims.
All retained trees, records, and baseline arrays are immutable.

The paper also defines stricter named link/cut/label operations. The
reference exposes the more compact assign/delete primitive; strict
membership checks can wrap it without changing the asymptotic accounting.

## Reproduce verification

Python 3.10 or newer is required.

~~~bash
python3 run_checks.py
~~~

This runs unit tests, exhaustive terminal-refinement verification through
six vertices, an independent noncommutative centroid audit, memory
retirement checks, and the subdivision experiment. It writes
results/validation_report.json and results/validation_output.txt.
The final report must say that its status is passed.

Individual commands:

~~~bash
python3 -m unittest discover -s tests -v
python3 tests/verify_virtual_locality.py --max-n 6 --output results/virtual_locality.json
python3 tests/verify_centroid_monoid.py --output results/centroid_monoid.json
python3 tests/record_memory_results.py
python3 experiments.py
~~~

The operation-count experiment runs the same 11 edits and 55 queries on
subdivisions with 33 through 65,537 original vertices. All online operation
counts are identical; preprocessing grows and is recorded separately.
These are transparent reference counters, not timings against a production
dynamic-tree library.

## Build the paper

The archive includes a compiled PDF. To rebuild:

~~~bash
python3 make_figures.py
cd paper
tectonic --keep-logs anchorforest.tex
~~~

With a conventional TeX distribution, use:

~~~bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error anchorforest.tex
bibtex anchorforest
pdflatex -interaction=nonstopmode -halt-on-error anchorforest.tex
pdflatex -interaction=nonstopmode -halt-on-error anchorforest.tex
~~~

The paper uses standard AMS, Latin Modern, geometry, booktabs, hyperref,
listings, fancyhdr, enumitem, and related packages. Its exact validation
summary is included as paper/validation_summary.tex.

## Research scope

AnchorForest combines known static path oracles, known virtual-tree
refinement, dynamic trees, and the live-memory persistence strategy used
in ProveIt's PatchForest. The proposed contribution is extending current
support accounting to actual topology changes, with cancellation and
arbitrary online query endpoints. This is a research draft with a proved
composition, not a certified claim of priority.

The baseline is connected and fixed. Live versions may be disconnected.
General cyclic graphs, vertex insertion, whole-component mass or diameter,
cross-version merges, and bulk rebasing are outside this result.
The prototype has not been integrated into Durable7 or committed to ProveIt.
