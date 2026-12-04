# Source provenance

Prepared on 3 December 2026, using the user's America/Los_Angeles date.

## Durable7

Repository: https://github.com/VladimirReshetnikov/Durable7

Pinned commit: **6ca5902dba08d1b8eab5892274f8fcdf875ca73c**

Primary materials reviewed through the GitHub connector:

- [README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md)
- [Data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md)
- [Field-guide LaTeX](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/book/durable7-data-structures.tex)
- [Frontier catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md)

Relevant existing structures include PersistentDeltaMap, PersistentRunDeltaVector,
ContextualRankSequence, monotone-action heaps, ancestral sequence structures,
and the ancestral connection forest. These were screened out as reinventions.
The emphasis on exact current deviations and branch-correct persistence informed
the proposed contract.

## ProveIt designs

Repository: https://github.com/VladimirReshetnikov/ProveIt

Pinned commit: **3bc8c01506d01784e0f7a2c0926b10c728c59c82**

Inventory read:
[docs/design/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/3bc8c01506d01784e0f7a2c0926b10c728c59c82/docs/design/README.md)

The catalog was read in full to identify existing families. This was
catalog-level screening, not an audit of every design paper or codebase.
Particularly relevant were sparse-deviation forests, persistent tree inference
and PatchForest, general persistent inverse indexes, PanelPatch, RangeInverse,
and transport sensitivity on trees and cactus networks.

SchurPatch uses a fixed tree precision baseline, supports local changes that
may add cycles, and maintains exact arbitrary-vertex covariance/resistance
readout. It assumes no theorem from the recent fast-matrix-multiplication
catalogs.

## Literature and creation

Verified primary references are in paper/references.bib and docs/related_work.md.
Key antecedents include Kron reduction, low-rank inverse updates, tree Gaussian
inference, TreeIndex, dynamic resistance indexes, and Tree+DAG. The search was
focused and does not establish historical priority.

No outside paper or repository implementation was copied into this artifact.
The mathematical argument is self-contained apart from credited standard
linear algebra and LCA preprocessing. Separate model agents reviewed the
algebra/code and wrote an independent dense test oracle. Their review is
model-assisted, not external human peer review.

All correctness results use exact rational equality. Actual reports are
included in results/. Operation counters are distinguished from timing
measurements. The PDF was compiled from the included LaTeX and visually
inspected. No remote repository changes are part of this delivery.

