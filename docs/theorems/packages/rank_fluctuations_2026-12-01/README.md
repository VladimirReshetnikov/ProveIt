# Rank fluctuations invisible to every moment

Research synthesis for Vladimir Reshetnikov — December 1, 2026.

## Main result

Taking the ProveIt rank-pattern realization theorem as a premise, the paper constructs actual elliptic curves E_m and totally real multiquadratic fields K_m of degree 2^(2m), with full BSD over every intermediate field. Choose uniformly from **all** degree-2^m intermediate fields F and normalize the ordinary rank by

    Z_m = 2^(1-m/2) (rank E_m(F) - 2^(m-1)).

Every polynomial moment of Z_m converges, but its probability distribution does not. The even and odd subsequences have different explicitly computed limits with exactly the same entire moment sequence. Their probabilities of zero are approximately 0.439437895999 and 0.560562104001. The common even moments are 1, 3, 15, 135, 2295, 75735, ...; odd moments vanish.

The paper also proves an exact finite histogram for every intermediate degree, a quantitative approximation theorem uniform in dimension and codimension, rank identities for orthogonally paired subfields, and exact proportionality with high probability when the elliptic curve is fixed.

## What is new and what is assumed

The ordinary-rank realization and complete uniform-subfield analysis are the contribution developed here. Random quadratic weight distributions and the underlying same-moment random-matrix phenomenon are classical and explicitly credited to Sloane–Berlekamp, Poonen–Rains, and Wood. Historical novelty of this arithmetic synthesis is supported by the inspected sources, not certified exhaustively.

Arithmetic existence and simultaneous full BSD use the accepted ProveIt realization theorem. The finite geometry and probability arguments are proved in full. No explicit numerical elliptic curve or field generators are constructed, and no completed Lean formalization is claimed.

## Contents

- `rank_fluctuations.pdf`: the compiled 20-page paper.
- `rank_fluctuations.tex` and `sections/*.tex`: all LaTeX sources required to rebuild it.
- `code/verify_exact.py`: standalone exact integer/rational census and exhaustive verifier; Python standard library only.
- `code/plot_laws.py`: generates the vector figures and numerical limiting-law data; requires matplotlib and mpmath.
- `data/verification_results.json`: exact verification output.
- `data/limit_laws.json`: numerical atoms, product constants, and common moments.
- `figures/`: vector PDF plots and PNG previews.
- `SOURCE_MAP.md`, `sources.json`: pinned source dependencies and historical comparison.
- `formalization_outline.md`: an implementation roadmap, not a claimed formal proof.
- `PROOF_AUDIT.md`: assumption boundary and verification coverage.
- `build.sh`: rebuild commands.
- `SHA256SUMS.txt`: checksums of the delivered files.

## Reproduce

From this directory:

```bash
python3 code/verify_exact.py --json data/verification_results.json
python3 code/plot_laws.py
latexmk -pdf -interaction=nonstopmode -halt-on-error rank_fluctuations.tex
```

The first command needs only Python 3.10 or newer. The second uses matplotlib and mpmath. The last needs a TeX installation with the packages named in the preamble. The included PDF figures allow rebuilding the paper without running Python.

The verifier exhaustively checks all 16 Grassmannians with ambient dimensions 0, 2, 4, and 6, and all six constant-zero quadratic-polynomial ensembles through five variables. It verifies finite binary linear algebra, not elliptic curves or the imported arithmetic premises.

## A small exact example

For a degree-64 ambient field, all 1,395 degree-eight intermediate fields have the following ranks:

| Rank | Number of fields |
| ---: | ---: |
| 0 | 30 |
| 2 | 630 |
| 4 | 665 |
| 6 | 70 |

The formulas and exhaustive enumeration agree exactly.

## Source snapshot

ProveIt commit `102645a403590ae717752071c17419bd54209d16`. The `web` subdirectory was inspected, including the relevant upstream Goldfeld and full-BSD statements, families 006 and 002. See the source map for stable links and the scope of each dependency.
