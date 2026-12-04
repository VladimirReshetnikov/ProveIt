# CanopyBridge

**Persistent tree distributions with exact transport comparisons that adapt to shared update history.**

CanopyBridge stores nonnegative masses on a fixed weighted tree. An edit returns a new version while every earlier version remains available. You can assign one vertex's mass, scale an entire rooted subtree, or scale the whole distribution. Any two retained versions can then be compared using exact tree 1-Wasserstein distance.

The main result is a branch-sensitive comparison bound. After preprocessing the tree, a local edit takes `O(log²(n+1))` worst-case time and new space. Comparing versions separated by only a few edits can take polylogarithmic time even when a subtree scaling, followed by normalization, changes a linear number of probabilities. General comparisons remain `O(n)` in the worst case.

The package contains a research paper, an exact Python reference implementation, independent correctness oracles, adversarial tests, and reproducible operation-count experiments. The contribution claimed here is the representation and its proved update/comparison guarantees. The paper attributes the classical tree transport identity and the standard data-structural ingredients, and does not establish a global priority or optimality claim.

## Start here

| File | Purpose |
| --- | --- |
| `paper/canopybridge.pdf` | Compiled research paper: definitions, algorithms, proofs, comparisons, and experimental results |
| `paper/canopybridge.tex` | Main LaTeX source; loads the companion section, reference, and generated table files in `paper/` |
| `src/canopybridge.py` | Reference implementation; Python standard library only |
| `tests/test_canopybridge.py` | Branching histories, dense oracle comparisons, independent small transport optimization, primal/dual checks, and API contracts |
| `tests/test_adversarial.py` | Zero scaling, regrowth, heavy-chain boundaries, deep trees, and persistent replay |
| `tests/oracle.py` | Independent exact reference calculations |
| `experiments/run_experiments.py` | Reproduces exact structural-operation measurements and verifies every reported distance |
| `experiments/make_figures.py` | Regenerates the paper's plots from the recorded measurements |
| `experiments/validate.py` | Runs all tests and records source hashes, exact check counts, and the validation table |
| `examples/demo.py` | Executable seven-vertex example, branching, and zero-scale regrowth |
| `results/scaling.csv` and `results/scaling.json` | Recorded operation counts and exact answers |
| `results/workload_details.json` and `results/environment.json` | Workload parameters, provenance, and environment information |
| `docs/correctness_audit.md` | Independent mathematical and implementation audit, including the scope of validation |
| `docs/SOURCE_AUDIT.md` and `docs/source_manifest.json` | Inspected repository snapshots, exact paths, primary references, and novelty boundaries |
| `docs/proof_notes.md` and `docs/REVIEW.md` | Supplementary proofs and conceptual review |
| `docs/proof_notes.md` | Expanded representation invariants and comparison proof |
| `docs/source_manifest.json` | Pinned repository revisions, inspected paths, and source hashes |
| `Makefile` | Convenient reproduction targets |

## A seven-vertex example

The root is vertex 0. Vertices 1 and 2 are its children; vertices 3 and 4 are children of 1; vertices 5 and 6 are children of 2. The two edges leaving the root have lengths 2 and 3, and the four leaf edges have length 1.

Run from this directory with `PYTHONPATH=src python3`, or place `src` on your Python import path:

```python
from fractions import Fraction
from canopybridge import CanopyBridge, TreeGeometry

geometry = TreeGeometry(
    parent=[-1, 0, 0, 1, 1, 2, 2],
    edge_length=[0, 2, 3, 1, 1, 1, 1],
)
bridge = CanopyBridge(geometry)

a = bridge.build([0, 0, 0, 1, 1, 1, 1])
b = a.scale_subtree(1, 2)

assert a.weights() == (0, 0, 0, 1, 1, 1, 1)
assert b.weights() == (0, 0, 0, 2, 2, 1, 1)
assert a.total == 4
assert b.total == 6

# Each input is normalized independently by default.
assert bridge.distance(a, b) == Fraction(7, 6)

# Positive net flow travels from the named subtree toward its parent.
assert bridge.edge_flow(a, b, 1) == Fraction(-1, 6)
assert bridge.edge_flow(a, b, 2) == Fraction(1, 6)

# Old versions remain valid and can be edited again.
c = a.scale_all(0).set_weight(6, 1)
assert c.weights() == (0, 0, 0, 0, 0, 0, 1)
assert a.weights() == (0, 0, 0, 1, 1, 1, 1)
```

After normalization, `a` puts probability `1/4` on each leaf. Version `b` puts `1/3` on each left leaf and `1/6` on each right leaf. The two root edges contribute `(2+3)/6 = 5/6` to the transport cost; the four leaf edges contribute `4/12 = 1/3`. The sum is `7/6`.

## Interface and semantics

`TreeGeometry(parent, edge_length, root=0)` validates a fixed rooted tree. The root's parent is `-1`, and its edge-length entry must be zero. Every other edge length is nonnegative. Vertex names need not be topologically ordered. Geometry construction uses iterative traversals, so a deep input tree does not consume a Python call frame per tree level.

`CanopyBridge(geometry).build(weights)` creates a `Distribution`. The following operations preserve the input version:

| Operation | Meaning |
| --- | --- |
| `v.set_weight(vertex, value)` | Assign a nonnegative local mass |
| `v.scale_subtree(vertex, factor)` | Multiply all local masses in that rooted subtree, including its root |
| `v.scale_all(factor)` | Multiply every local mass |
| `v.weight(vertex)` | Read one local mass |
| `v.subtree_mass(vertex)` | Read the total mass of a rooted subtree |
| `v.total` | Read the total unnormalized mass |
| `v.weighted_depth_sum` | Read the sum of local mass times distance from the root |
| `v.weights()` | Materialize local masses in vertex-number order |

The transport operations are:

| Operation | Meaning |
| --- | --- |
| `bridge.distance(a, b)` | Exact 1-Wasserstein distance after independent normalization |
| `bridge.distance(a, b, normalize=False)` | Exact balanced transport cost for equal-total measures |
| `bridge.edge_flow(a, b, vertex)` | Signed optimal net flow on the named vertex's parent edge |
| `bridge.weighted_unifrac(a, b)` | The normalized weighted UniFrac ratio defined in the implementation |
| `bridge.flow_discrepancy(a, b)` | Unnormalized subtree-flow discrepancy, permitting unequal totals and a reservoir at the root |

Zero scaling is supported without division by an old scale factor. A zero-total measure remains a valid stored object, but cannot be normalized; normalized comparisons involving it raise `ValueError`. With `normalize=False`, the totals must agree, and two zero measures are permitted. Unequal-total `flow_discrepancy` is a separately defined rooted discrepancy. The UniFrac ratio is presented as a dissimilarity, with no claim that this normalization is a metric.

Numerical inputs must be Python `int` or `fractions.Fraction`; floats and booleans are rejected. Queries require the same `TreeGeometry` object so the coordinate systems agree. Results are exact fractions. `edge_flow` returns a net edge flow, not a materialized source-to-target coupling.

## Complexity guarantees

Let `n` be the number of tree vertices. Let `h` be the maximum number of heavy-chain intervals in a root path; heavy-light decomposition gives `h ≤ 1 + floor(log₂ n)`.

For two versions with a common ancestor, let `k` be the total number of public edits on the two branches after that ancestor. Let `r` count their primitive interval operations on the subtree-mass array: additions on heavy-chain intervals and scalings on Euler subtree intervals. Whole-tree scalings require no interval boundaries and may be omitted from `r`. Then `r ≤ k(h+1)`.

For `r > 0`, write

\[
\Phi(n,r)=1+r\log_2\!\left(1+\frac nr\right),
\qquad \Phi(n,0)=1.
\]

| Operation | Worst-case arithmetic time | New persistent storage |
| --- | --- | --- |
| Build geometry and one initial version | `O(n)` | `O(n)` |
| Fork an existing version | `O(1)` | `O(1)` handle/reference |
| Point mass assignment | `O(h log(n+1))` | `O(h log(n+1))` |
| Rooted-subtree scaling | `O((h+1) log(n+1))` | `O((h+1) log(n+1))` |
| Whole-tree scaling | `O(1)` | `O(1)` handles; no new cores |
| Total mass or weighted depth sum | `O(1)` | None |
| Point mass, subtree mass, or one edge flow | `O(log(n+1))` | No new persistent cores |
| Exact transport comparison | `O(Φ(n,r))`, and always `O(n)` | No new persistent cores |
| Materialize all local masses | `O(n)` | `O(n)` output |

The same comparison bound applies to `weighted_unifrac` and `flow_discrepancy`. The UniFrac denominator is obtained from two cached weighted depth sums.

The branch-sensitive bound can be used with **any common ancestor**. The ancestor and its edit log are analysis witnesses; the query receives only the two versions. The query traverses shared representation directly. A convenient consequence is `O(1 + k log²(n+1))` arithmetic time, capped by the general linear traversal bound. The sharper formula improves on that estimate when many interval boundaries share segment-tree paths. When `r ≥ n`, `Φ(n,r)` is already `O(n)`.

Comparisons between independently built distributions still work, with the general `O(n)` guarantee. Equal contents do not imply equal core identities. Restoring earlier values does not erase previously copied boundary nodes, so the parameter is update history from a common ancestor, rather than the number of coordinates that currently differ.

These are arithmetic-operation and structural-space bounds. Exact rational numerators and denominators can grow; their bit costs are additional. A Python operation counter is not a CPU-instruction count or a measured wall-clock speedup.

## Why the representation works

The classical tree formula expresses transport as a weighted sum of absolute subtree-mass differences. A point mass assignment changes those subtree masses along a root path. Scaling a rooted subtree multiplies the subtree-mass values inside it and adds a constant to the values on its proper ancestor path.

Heavy-first Euler order represents both kinds of changes with a small collection of intervals. Each stored segment has an immutable core and a separate affine view. A transformation covering a whole segment changes only that view, preserving exact shared identity between versions.

On a shared segment within one heavy chain, the subtree masses are monotone; the difference between the two affine views has at most one sign transition. A shared segment crossing several heavy chains has no additive tag, so its residual has uniform sign. Both cases allow aggregation without visiting every affected vertex. The comparison proof counts interval boundaries and sign transitions to obtain `Φ(n,r)`.

One subtlety matters after zero scaling: a core constructed during an unfinished compound update need not itself be monotone. The implementation uses monotonicity only when a valid finished view has a positive effective multiplier. Constant residuals require no such assumption. The paper and independent audit state this invariant explicitly.

## Reproduce the results

### Requirements

- Python 3.10 or later for the implementation, tests, and measurement script. These use only the standard library.
- Matplotlib for figure generation.
- XeLaTeX with `fontspec`, `unicode-math`, Latin Modern fonts, and DejaVu Sans Mono for PDF compilation.
- GNU Make is optional; all commands below can be run directly from this directory.

Run the complete test suite:

```sh
PYTHONPATH=src:tests python3 -m unittest discover -s tests -v
```

To regenerate the validation log, JSON receipt, and LaTeX validation table as well, run:

```sh
python3 experiments/validate.py
```

Then regenerate the experiment records:

```sh
python3 experiments/run_experiments.py
```

Every measured transport result is checked against an independent linear-time exact oracle. The script writes the CSV/JSON files in `results/` and records workload and environment information. It measures core allocations and structural visits. The suite includes balanced trees, paths, stars, combs, bulk changes, and increasingly distant branches.

For a smaller run without replacing the full results:

```sh
python3 experiments/run_experiments.py --quick --output results/quick
```

Regenerate the figures:

```sh
python3 experiments/make_figures.py
```

Compile the paper from its LaTeX source:

```sh
cd paper
xelatex -interaction=nonstopmode -halt-on-error canopybridge.tex
xelatex -interaction=nonstopmode -halt-on-error canopybridge.tex
```

Alternatively, use `make test`, `make experiment`, `make figures`, or `make paper`. `make all` runs these four stages in order. The `paper` target compiles using the figures already present; it does not silently rerun the experiments.

## Evidence and limits

The mathematical paper proves the stated representation and bounds. Behavioral tests compare arbitrary branching histories against dense exact arrays. Small integer-mass cases are also checked against an independent minimum-assignment solver, and separate checks verify primal/dual transport certificates. The adversarial suite covers zero scaling and regrowth, temporary nonmonotonicity during subtree repair, old-snapshot replay, and a 4,097-vertex chain.

This is a research prototype. It has not been formalized in a proof assistant or integrated into Durable7's multi-language public API. Tree topology and edge lengths are fixed. Comparisons return scalar cost or individual net edge flows; a complete transport coupling has its own output cost. The experiments substantiate the reported structural counts, while production performance and the full prior-art boundary remain subjects for further evaluation.
