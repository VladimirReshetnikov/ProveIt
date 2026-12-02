# Coarsening-invisible obstructions to asymptotic tensor conversion

Research note, December 1, 2026. Read `paper.pdf` first.

## Main contributions

* For every field and tensor order r >= 3, an arbitrary finite list of spectral points fails to decide asymptotic restriction, even on pairs locally isomorphic after every proper party grouping. The counterexamples use a fixed finite alphabet of direct-sum constituents built from at most 2r+2 binary wires, with local constituent dimensions at most 64.
* A three-dimensional spectral order cone has a continuum of exposed dual rays.
* Arbitrarily large antichains of tensors with identical proper coarsenings; an explicit binary-wire 27 x 36 x 27 pair. For a family of three-party examples, both global conversion rates are at most 6/7+o(1), although all two-party grouped rates equal one.
* Arbitrary prescribed finite strict rankings at selected Euclidean spectral points can be encoded within a single coarsening-equivalence class.

The new arguments assume the Euclidean-price theorem as stated in the upstream OpenAI preprint. No independent verification of that theorem, completed Lean formalization, global novelty certificate, or resolution of a named open problem is asserted. The 6/7 is an upper bound, not an exact optimum. All comparisons are about local linear restrictions and algebraic degeneration, not general LOCC or arbitrary norm-approximation protocols.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: self-contained mathematical development and references.
- `code/verify.py`: standard-library-only finite exact checks of graph coarsenings, determinant formula, polynomial realization, and rate certificates.
- `verification/results.json`, `verification/run.txt`: recorded successful run, including all pair merges for r=3,...,7, and exact integer spectral evaluations for q=2^(5n).
- `verification/explicit_example_r3.json`: positive wire descriptions of the explicit 27 x 36 x 27 pair; each repeated graph is a distinct direct-sum block.
- `provenance/sources.json`: inspected source locations and Git blob IDs.
- `verification/proof_review.txt`: main proof obligations and status.
- `SHA256SUMS.txt`: integrity hashes.

Rebuild from this directory using `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` three times. Run `python3 code/verify.py` to regenerate JSON outputs. Finite checks are supplementary, not a substitute for the mathematical proofs.
