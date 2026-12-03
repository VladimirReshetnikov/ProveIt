# All-length simple paths and exact sampling

This companion develops two extensions of the pinned ProveIt Hamiltonian feedback-rank theorem:

1. Exact complete length profiles of simple directed cycles and simple directed paths, including mandatory vertices, in time polynomial in the input length and `binom(n+r,r)`, times `2^{O(beta/sqrt(log(beta+2)))}`.
2. Exact weighted sampling, plus ordinary deterministic ranking/unranking for zero-one instances, with the same exponential factor. Prescribing `q` vertex-disjoint nontrivial directed paths increases the feedback parameter by at most `q`; a growing single prefix costs at most one further unit.

Here `A = S + U V^T`, `r` is the supplied low-rank width (compressible to actual rank), and `beta` is the feedback edge number of the simple undirected off-diagonal support of `S`. The actual matrix must be nonnegative for sampling; its supplied decomposition may have arbitrary signs. Rational precision is included in the polynomial input factor. Exact fair-coin sampling has an expected bit-time guarantee. No polynomial-space guarantee is asserted.

The paper proves the all-length determinant/permanent filter, the finite-state inactive-vertex extension, the structural compression bound, and the path-contraction stability argument. Its fast signed routing solver is accepted from the referenced ProveIt package, as instructed in the research task. Without that solver, enumerating the same kernel gives the unconditional `2^{O(beta)}` factor. Thus fixed-rank forest corrections have polynomial counting/profile complexity and expected polynomial exact-sampling complexity without the imported speedup.

## Files

- `paper.tex` and `paper.pdf`: complete mathematical paper.
- `verify_extensions.py`: standard-library Python finite checker.
- `verification.json`: recorded deterministic verification results.
- `source_manifest.json`: exact source paths, pinned revision, URLs, and source-content SHA-256 digests.

## Reproduce the finite checks

Run `python3 verify_extensions.py` from this directory. No third-party Python dependencies are needed. The program uses exhaustive enumeration on small instances; it is deliberately not an implementation of the accepted asymptotic routing backend. Its checks validate the new identities and structural reductions, not the upstream theorem or historical novelty.

## Rebuild the paper

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a standard LaTeX installation containing the packages in the preamble. The delivery PDF was compiled and visually inspected separately by the parent task.

## Source and novelty scope

The source revision is `56e6db45775ae9f89aa70c3a2a6f68da11a805c8` of `VladimirReshetnikov/ProveIt`. The main dependency is `docs/theorems/packages/theoretical-computer-science/hamiltonian_feedback_rank_2026-12-01/main.tex`, especially its signed routing contraction lemma. The web catalog's uniform counting theorem was also inspected as context.

The source already proves the Hamiltonian count and endpoint-weighted Hamiltonian path sum; these are not claimed as new. It explicitly leaves exact sampling unresolved because parameter stability under repeated conditioning is not proved there. This companion supplies that stability and adds the entire all-length profile. A catalog comparison supports this distinction; no global priority certification or new Lean verification is asserted.
