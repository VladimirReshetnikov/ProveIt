# SeparatorPatch

**Exact shortest paths in sparse persistent graph scenarios**  
Research draft prepared for Vladimir Reshetnikov, December 3, 2026.

Start with **`paper/paper.pdf`**. Its complete LaTeX source is `paper/paper.tex`
and the adjoining section files. The paper is self-contained apart from the
explicitly cited classical worst-case top-tree theorem.

## Main result

Let a fixed directed allowed-arc graph have a supplied tree decomposition with
`N` bags and maximum bag size `b`. Weights are nonnegative; infinity disables
an allowed arc. In a selected version, `k` counts weights currently different
from the shared baseline, rather than the number of edits in its history.

After `O(b³ N log(N+2))` shared preprocessing and `O(b² N log(N+2))` storage:

| Operation / variant | Worst-case time |
|---|---|
| Mutable general-tree arc edit or exact distance | `O(b³ log(k+2))` |
| Fully persistent general-tree edit or exact distance | `O(b³ log(k+2) + log²(k+2))` |
| Fully persistent path-decomposition edit or exact distance | `O(b³ log(k+2))` |
| Fork any retained version | `O(1)` |

For an edit use the maximum of the before/after deviation counts. An arbitrary
terminal pair can be supplied to every distance query. Restoring a weight
immediately removes that deviation. The general persistent edit allocates
`O(b² log(k+2) + log²(k+2))` cells; the path variant allocates
`O(b² log(k+2))`.

At fixed width and `k = polylog N`, these become `O(log log N)` for the mutable
and direct path variants, and `O((log log N)²)` for the general fully persistent
variant. The named published comparison point has `O(log N)` updates and
distance queries at fixed width, with cheaper shared preprocessing. This is
a sparse-scenario improvement, not a claim to dominate every distance oracle.

## How it works

Every changed arc pins its owner bag. The LCA closure of those bags, the root,
and temporary query-terminal bags contains only `O(k+1)` nodes. Clean regions
are replaced by complete distances among their separator ports. These
summaries retain both within-separator and between-separator distances; this
allows shortest paths to cross a separator repeatedly. A dynamic contraction
tree handles the small remaining scenario.

Full persistence uses an explicit live-record simulation with immutable
matrix payloads. A path decomposition instead permits direct immutable AVL
storage of dirty factors, with disjoint sparse tables answering all unchanged
gaps. The latter is implemented with the stated arithmetic operation bound.

## What is implemented

| File | Status |
|---|---|
| `code/path_index.py` | Asymptotically faithful, fully persistent path specialization. |
| `code/general_tree.py` | General-tree correctness validator. Explicitly contracts the virtual skeleton and uses a quadratic static corridor cache. |
| `code/algebra.py` | Exact complete boundary closures and elimination. |
| `code/persistent_avl.py` | Immutable sparse override dictionary used by the general validator. |
| `code/test_path_index.py`, `code/test_general_tree.py` | Differential and adversarial tests. |
| `code/experiment_path.py`, `code/run_general_experiments.py` | Reproducible operation counts. |
| `verification/THEORY_REVIEW.md` | Independent review of the proof and its limits. |
| `CLAIMS.md` | Proof, implementation, and novelty status for each principal claim. |
| `SOURCES.json` | Reviewed repository snapshots and primary literature. |

The general-tree **worst-case top-tree backend is not implemented**. Its
complexity is justified by the paper's reduction to the published classical
interface, not by the slower validator. The path implementation does realize
its theorem. Both code READMEs document their actual contracts.

## Run everything

Python 3.10+ is sufficient for all code; no external Python packages are needed.

```sh
python3 reproduce.py
```

This runs all **19 tests**, regenerates JSON/CSV operation counts, and writes
`results/reproduction_log.txt` and `results/reproduction_receipt.json`.

To also rebuild the PDF, install Tectonic or a working TeX Live installation
with `latexmk` and the ordinary packages declared in `paper/paper.tex`, then run:

```sh
python3 reproduce.py --pdf
```

The supplied PDF was compiled with Tectonic. On a conventional installation,
the source can also be built by running `latexmk -pdf paper.tex` in `paper/`.

## Evidence included

- Path tests create 612 randomized branching updates and perform 1,260 full
  snapshot checks against all-pairs shortest paths, including repeated checks
  of historical snapshots.
- Additional tests cover repeated bags, reordered ports, late arc ownership,
  all 540 intervals over 12 specific retained scenarios, AVL rotations,
  restoration, and exact finite arithmetic.
- The general validator performs 4,620 differential distance checks across
  924 arbitrary-branch edits, plus 1,200 independent branching AVL operations.
- Fixed regressions include repeated separator crossing, clean side-branch
  shortcuts, stale outside-baseline paths, zero cycles, infinity, disconnected
  graphs, and invalid inputs.
- The same eight-edit/restoration replay uses 68 AVL visits, 45 constructed AVL
  nodes, 161 linkage compositions, and 171 closures on each of 63, 255, 1,023,
  and 4,095 bags. These are online operation counts, excluding preprocessing;
  they are not timing speedups.

## Scope and research status

The principal theorem assumes a supplied fixed decomposition and fixed
allowed arc support, exact nonnegative arithmetic, and handle-based access.
It returns distances, not an explicit list of every arc on a shortest path.
Bit complexity and large decomposition width can dominate practical costs.

The paper credits separator-distance methods, top trees, persistence, and the
ProveIt sparse-scenario designs, especially PatchForest/AnchorForest. It claims
the specific current-deviation distance interface and derived bounds as a
research proposal. Targeted prior-art review did not find the identical
contract, but publication priority is not established. The proofs have been
independently reviewed in this task and tested at the implementation level;
they are not formally mechanized or externally peer reviewed.
