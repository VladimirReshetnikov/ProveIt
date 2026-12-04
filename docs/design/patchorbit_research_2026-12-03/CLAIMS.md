# Claims and evidence

## Guaranteed by the paper's construction

| Claim | Proof location | Required backend or model |
| --- | --- | --- |
| At most 8k retained vertices between queries | Lemma “Size in the current support” | k counts present nonbaseline successors; source and target roles counted with multiplicity |
| At most two new vertices per terminal insertion | Lemma “Neighbor attachment” | Static DFS order and O(1) LCA |
| At most two removals per terminal release, plus constant anchor cleanup | Lemma “Local deletion” | Protected targets; virtual children distinct from actual outgoing arcs |
| Constant structural recourse per assignment/restoration/query refinement | Proposition “Constant recourse” | Balanced sparse dictionaries and child-list handles |
| Exact iteration, first hitting, transient/period/entry | Lemma “Exact expansion and intersection”; backend formulas | Positive weights count original transitions; static O(1) decoding |
| O(log(k+2)) deterministic worst-case operations | Theorem “Online sparse rewiring” | Worst-case top trees, balanced dictionaries, word RAM |
| O(Q log(K+2)) mutable graph work for peak support K | Main theorem and implementation discussion | Splay link-cut backend; actual restructuring retained between calls |
| Full persistence, O(log²(k+2)) worst-case time/new words and O(1) forks | Theorem “Fully persistent PatchOrbit” | Worst-case backend simulated through a persistent live logical-memory map |

## Executed evidence

The exact results and counts are in `results/summary.json` and the
component reports. Independent test oracles follow the explicit function
until repetition. Weighted-kernel tests either expand weights to unit
edges or directly accumulate weights along a raw visited-vertex orbit.
They do not call the implementation's LCA, virtual-tree or dynamic-tree
routines. The source includes all seeds and test sizes.

`code/measure.py` records operation counts. Its ambient-size experiment
stretches unchanged paths while preserving the logical transcript, and
requires identical online counts. The support experiment records actual
counts without fitting a growth model. These data corroborate mechanism
and implementation behavior; asymptotic guarantees follow from the proofs.

## Explicit nonclaims

- The shipped Python class is not fully persistent, not thread-safe,
  and not a worst-case top-tree implementation.
- Python dict capacity is not guaranteed to shrink to current logical size.
- Word-RAM time does not make arbitrary-precision division constant time.
- The result does not improve the unrestricted worst-case n-vertex
  pointer-following problem when k = Theta(n).
- The source search is not a proof of first publication or optimality in k.
- Static preprocessing, baseline replacement, and listing an orbit are
  charged explicitly; none is a constant-time bulk operation.
- The tests are not machine-checked formal proofs.

The scoped new design is the maintained online reduction in the current
number of changes. Standard ingredients and the close offline compression
precedent are credited in the manuscript and source notes.
