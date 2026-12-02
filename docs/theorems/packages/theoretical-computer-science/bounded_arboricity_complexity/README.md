# Subexponential vertex deletion to bounded arboricity

Research note, 2 December 2026. Start with `paper.pdf` (10 pages).

## Results

Under OpenAI's catalogued Boolean tensor-contraction theorem, the paper proves:

- Deterministic polynomial-space vertex-subexponential algorithms for minimum vertex deletion to any fixed arboricity or pseudoarboricity bound on arbitrary simple graphs; exact histograms of ordered forest decompositions and bounded-outdegree orientations.
- Exact unweighted induced-pseudoforest counts by size and a prescribed number of unicyclic components, even for every number up to `2^((log n)^(1/12))` at once, with an explicit uniform subexponential exponent.
- Exact sparse-tail induced-edge histograms, with vertex pins and optional local degree lists.

The main fixed-parameter exponent is `O(n (log log n)^(2/3)/(log n)^(1/6))`; for the growing cycle-count range it is `O(n (log log n)^(2/3)/(log n)^(5/36))`. All logarithms are base 2 up to harmless constants. The main proof uses a disjoint high-degree branching lemma, a signed whole-edge orientation identity, block sign reconstruction, and a canonical-root cycle filter.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: complete human-readable proofs and bit-complexity analysis.
- `verify.py`, `verification.txt`: standard-library finite exact checks and recorded output.
- `SOURCES.md`: provenance, closest prior art, and scope.
- `Makefile`: PDF build and validation.
- `SHA256SUMS`: checksums of delivered files.

Run `sha256sum -c SHA256SUMS` before rebuilding. Run `python3 verify.py` to reproduce finite tests and `make pdf` with TeX Live to rebuild the manuscript. The checks enumerate small instances and signed configurations; they do not implement the imported fast tensor-contraction algorithm or validate the asymptotic runtime experimentally.

## Status

The upstream theorem is assumed as requested. The new reductions are proved in the manuscript, not formally verified in Lean or Rocq. Wu and Wang (arXiv:2611.02548) already obtained exact induced-forest counts with a stronger exponent; no novelty claim is made for that case or the general signed forest/high-degree branching ideas. Novelty is a candidate, not a worldwide-priority certification. The certificate histograms for arboricity are not unweighted counts of retained vertex sets; the paper does not solve unrestricted unweighted pseudoforest counting. No repository was modified.
