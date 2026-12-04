# PanelPatch: Small Experiments on Large Persistent Matrices

Research manuscript and exact reference implementation, 3 December 2026.

## Main result

PanelPatch adds economical selected inverse panels, simultaneous hypothetical
patch certificates, and reusable coordinate sandboxes to the compact fully
persistent BranchWood representation.

Under the accepted full rectangular multiplication upper law recorded in
ProveIt's OpenAI 379 web catalog, put

- q = 12991/9920 = 1.3095766129...;
- kappa0 = 4025/12991 = 0.3098298822...;
- sigma = 37/31 = 1.1935483871....

A selected inverse panel with at most n^kappa0 rows and columns costs
O(n^(q+epsilon)) in the worst case. Updates retain the existing
O(n^(1.31+epsilon)) amortized bound over arbitrary online branching,
and retained space remains O(n^2 + U*n^sigma).

The implementation gathers three selected blocks from immutable checkpoint
factors. It uses the existing local LDU factorization instead of recomputing
the costly internal block. No additional dense matrix is retained per
historical version.

### Sparse sensitivity

For a nonsingular base and a simultaneous list of sparse changes, one panel
supports determinant, rank, a requested changed inverse panel, all
determinant derivatives, and all leave-one-out determinants. Rank and
determinant remain defined for singular outcomes; an inverse is returned
only for a nonsingular final matrix.

The same readout improves compact RankLens. For s=R^kappa hypothetical
changes, its documented exponent min(q+2*kappa, 9/4) becomes
max(g(kappa), (9/4)*kappa), with the piecewise panel curve g proved in
the paper. It strictly improves that specified upper bound for every fixed
0 < kappa < 1. For example:

| Patch size | Documented compact RankLens | PanelPatch adapter |
| --- | ---: | ---: |
| R^(1/4) | 1.809577 | 1.309577 |
| R^(1/2) | 2.250000 | 1.386006 |
| R^(25/31) | 2.250000 | 1.814516 |

Numbers are leading field-operation exponents, omitting logarithmic factors
and arbitrarily small positive slack.

### Reusable sandbox

From a chosen version, extract G = A^(-1)[S,S], where |S|=k.
Maintain the 2k-dimensional matrix

    M(Delta) = [[I, -G], [Delta, I]].

Its top-right inverse block is the changed ambient inverse on S,
and det(A)*det(M) is the changed ambient determinant. The construction
works even when G is singular. Its initial inverse is known explicitly,
so opening the small backend costs only O(k^2) after extraction.

Subsequent local edits and queries cost O(k^(1.31+epsilon)) amortized and
O(k^q) worst case respectively, while local branches use
O(k^2 + V*k^sigma) space. The base and support stay fixed.

## Contribution and prior-art boundary

Inverse submatrix queries and the basic block algebra are established
techniques, including in van den Brand–Nanongkai–Saranurak (FOCS 2019).
General matrix-formula linearization is also established. The paper credits
these sources explicitly.

The contribution here is the realization on BranchWood's compact retained
state, the precise improvement of RankLens's documented scalar-readout
interface and open design direction, and the integrated persistent sandbox
contract. This is not a claim of a globally new ephemeral inverse exponent,
optimality, or first discovery of Woodbury/sensitivity queries.

## Files

- paper.tex, paper.pdf: complete paper with proofs and bibliography.
- code/panelpatch.py: new panel, sparse-certificate, and sandbox code.
- code/branchwood.py: attributed upstream exact persistent backend.
- code/verify.py: independent modular correctness/structure checks.
- code/check_exponents.py: exact rational calculations and plot generation.
- code/README.md: executable examples and API details.
- code/UPSTREAM.md: backend attribution.
- code/verification.json, code/verification.txt: recorded executable checks.
- artifacts/exponent_checks.json, exponent_table.csv, exponent_proof.txt:
  exact arithmetic results and the comparison proof.
- artifacts/exponent_profile.pdf, exponent_profile.png: standalone figure.
- sources.md, source_manifest.json: source review and pinned provenance.
- Makefile: verification and paper build commands.

## Reproduction

Python 3.10 or newer suffices for the exact algebra tests; no third-party
Python packages are needed for those tests.

    python3 code/verify.py
    python3 code/check_exponents.py

Only regeneration of the scientific figure uses Matplotlib. The figure
is already included in the archive. The exponent script runs its exact
standard-library checks before attempting figure generation.

For the PDF, use either Tectonic or a complete TeX Live installation:

    tectonic --keep-logs paper.tex

or

    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

The supplied PDF is already compiled. Bibliography entries are inside the
TeX source; no BibTeX download is needed.

## Scope of the evidence

The new deterministic algebra is implemented and checked over several
prime fields, including small characteristic. The implementation uses
classical multiplication, rank, and elimination. It does not implement or
benchmark the catalogued fast kernels. The randomized RankLens adapter is
proved in the paper but is not a complete new implementation of its outer
sketches or probabilistic protocol. The constant-size interpolation commit
procedure is also proved in the paper but is not implemented in the
reference executable.

All claimed fast exponents use the accepted catalog assumptions. Arithmetic
operations are not arbitrary-precision bit operations. This package is a
research artifact, not a production integration into Durable7, and does not
claim an independent Lean/Rocq formalization.
