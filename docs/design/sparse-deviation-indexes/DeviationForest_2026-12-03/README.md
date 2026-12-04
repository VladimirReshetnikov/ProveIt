# DeviationForest

**Dynamic forests whose operation cost depends on their current changes.**

Research manuscript and executable artifacts prepared on 3 December 2026,
in response to a research brief based on repositories maintained by
Vladimir Reshetnikov.

## Main result

Fix an immutable tree with `n` vertices. The current object is a forest on the
same vertices. Let `k` count the edge records that currently differ from the
baseline: deleted baseline edges, changed baseline edge labels, and inserted
nonbaseline edges. Restoring a record removes it from this count.

After shared preprocessing, the proposed structure supports cuts, links,
reweightings, restoration, connectivity, and ordered path aggregates in
**O(log(k + 2)) worst-case time**, with **O(k + 1) mutable words**, using a
worst-case top-tree backend. General constant-size monoid labels need
O(n log n) preprocessing and shared space. Scalar sums can use O(n)
preprocessing with a linear-space constant-time LCA structure; the supplied
prototype uses the simpler O(n log n) Euler sparse table.

Additional proved variants:

| Variant | Update | Query | Additional state |
|---|---:|---:|---:|
| Mutable, worst-case backend | O(log(k+2)) | O(log(k+2)) | O(k+1) current words |
| Fully persistent memory simulation | O(log²(k+2)) | O(log²(k+2)) | O(log²(k+2)) new words per update |
| Fully persistent whole-state copying | O(k+1) | O(log(k+2)) | O(k+1) new words per update |

The first row improves the standard O(log n) dynamic-forest guarantee when
log(k+2) = o(log n), for example k = polylog(n). It is O(1) for bounded k.
If k = n^α for constant α > 0, both operation bounds are Θ(log n), so that
case is not a strict asymptotic time improvement. Preprocessing is charged
separately. This is not a claim that every standard implementation actually
spends log n time on every query.

## Mechanism

Pin both endpoints of every active deviation and the baseline root. Retain
their LCA closure and compress unchanged paths. Maintain the edited forest
only on this O(k+1)-vertex kernel. Preorder predecessor/successor queries locate
a new pin's attachment using two static LCAs. A pin insertion or deletion
changes only constantly many kernel vertices and edges. Query endpoints are
temporary pins, so past queries do not accumulate in the state.

For component totals, a retained vertex `a` represents its baseline subtree
minus the baseline subtrees of its virtual children. Its mass is
`W(a) - sum(W(c) for virtual children c)`. This supports component sizes and
abelian-group totals without expanding hidden branches. The paper proves
this augmentation and sparse vertex-weight updates.

## What is actually implemented

`code/deviation_forest.py` is a mutable exact scalar-sum implementation. It
uses a deterministic AVL for preorder neighbors, a real splay link-cut
backend, endpoint reference counts, intrusive child lists, and compacted
Python dictionaries.

Its dynamic backend is **amortized**, not worst-case. Hash-table and Python
integer costs apply. A conservative history bound for a scenario begun empty
is O(q log(K+2)), where K is maximum simultaneous support. A copied arbitrary
splay state can carry an initialization-potential term; credits do not
transfer between clones. `clone()` copies O(k+1) sparse records and shares
the immutable baseline. It produces an independent mutable scenario, not a
constant-time persistent version.

`code/monoid_oracle.py` separately implements the generic static baseline
path oracle. It supports noncommutative monoids and distinct labels in the
two orientations of an edge. It is tested with singular 2×2 matrices over
F_101. The dynamic prototype itself remains sum-specific.

The worst-case top-tree instantiation, component-total backend, and persistent
memory simulator are theorem-level constructions and are **not** implemented
as production APIs in this package.

## Quick example

Run `python3 code/example.py`, or import from `code/`:

```python
from deviation_forest import DeviationForest, StaticTree

base = StaticTree(15, [((v - 1)//2, v, 1) for v in range(1, 15)])
f = DeviationForest(base)
f.cut(1, 4)
f.link(4, 6, 3)
f.reweight(2, 5, 5)
assert f.path_sum(8, 10) == 9
assert f.k == 3

g = f.clone()
g.reset(4, 6)
g.reset(1, 4)
g.reset(2, 5)
assert g.k == 0
assert g.path_sum(8, 10) == 4
assert f.path_sum(8, 10) == 9
```

`path_sum` returns `None` for disconnected vertices. A cycle-producing
insertion or restoration raises `CycleError` without changing the logical
forest. `None` is reserved for an absent edge and cannot be an edge weight.
Queries can rebalance internal trees. The prototype is not thread-safe.
The baseline is shared and must be treated as immutable by callers.

## Validation

All recorded checks passed:

- Main program: 40,000 randomized operations, 120,000 random path/connectivity
  pairs, 21,138 accepted random updates, 5,660 rejected random cycles,
  22,239 static path checks, 3,675 clean-exposure pairs, 36,450 adversarial
  path checks, and 3,900 independent-clone checks.
- Independent structural checker: every labelled tree with one through six
  vertices (1,442 trees), 43,615 marked sets, 107,885 mark insertions,
  107,885 deletions, and all 43,615 baseline-cut cases. It does not import the
  implementation.
- Static monoid oracle: 120,683 all-pairs comparisons on 63 trees, with
  377,511 total explicit assertions and 2,523 singular oriented matrix labels.
- A 4,096-deviation star shrinks back to one virtual vertex. Its four dynamic
  dictionary containers shrink from 442,696 bytes to 544 bytes; this is
  container capacity, not total memory.

The subdivision benchmark has exactly identical sparse primitive counts as
the baseline grows from 128 to 16,193 vertices while relevant topology and
operations are held fixed. It is not a practical-speed claim. The sparse
wrapper has substantial overhead and loses to the full-size splay comparator
on several measurements. See `benchmark.json` and the paper for both results.

## Reproduction

Python 3.10 or later is needed for the standard-library-only core and tests.
From this directory:

```sh
make example
make test
make paper
```

`make paper` uses Tectonic when available, otherwise `latexmk`/pdfLaTeX.
The required figure is already included. To regenerate it, install Matplotlib
and run `make figures`. The first Tectonic build may retrieve its TeX packages.
The `.tex` files also build with a normal recent TeX Live installation.

## Files

| Path | Purpose |
|---|---|
| `paper.pdf` | Complete compiled manuscript |
| `paper.tex`, `paper/*.tex` | Complete editable LaTeX source |
| `code/deviation_forest.py` | Mutable scalar path-sum forest |
| `code/monoid_oracle.py` | Generic static ordered-monoid oracle |
| `code/test_*.py` | Differential validation |
| `code/check_forest_lemmas.py` | Independent exhaustive structural checker |
| `code/benchmark.py` | Sparse/full primitive-count comparison |
| `code/example.py` | Worked example, including cycle rejection and clone |
| `figures/` | Exact worked-example figure in PDF and PNG |
| `validation.json`, `monoid_validation.json` | Executed validation records |
| `results/forest_lemma_checks.json` | Exhaustive checker result |
| `benchmark.json` | Both favorable and unfavorable measurements |
| `SOURCE_NOTES.md`, `source_manifest.json` | Literature boundary and source snapshots |
| `PROOF_REVIEW.md` | Review findings and remaining implementation scope |
| `results/build_validation.json` | Final build and validation summary |
| `SHA256SUMS` | SHA-256 digests of all other delivered files |

## Novelty and scope

Virtual trees, marked-tree projections, link-cut trees, top trees, and generic
persistent-memory simulations are classical. This manuscript proposes their
complete composition into an indefinitely maintained **current-deviation
topology** interface, including immediate cleanup, arbitrary query endpoints,
component totals, and versioning tradeoffs. The supplied repository designs
were checked for overlap. Closest published antecedents, especially Peckham
(1989) and Bilò et al. (2025), are credited explicitly.

The result is a proved parameterized improvement over stated comparators.
The literature search did not establish worldwide priority; the manuscript
does not claim a universal dynamic-forest breakthrough or a production-ready
library. It is intended as a concrete research proposal suitable for further
review, implementation, and formalization.
