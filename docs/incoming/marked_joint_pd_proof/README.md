# A marked joint Poisson–Dirichlet law for consecutive integers

Research note, 1 December 2026. This is an AI-assisted mathematical deduction accepting the specified repository results as correct, not an independent verification of the upstream manuscripts.

## Contents

- `paper.pdf`: 12-page mathematical manuscript.
- `paper.tex`: complete LaTeX source, including bibliography.
- `SOURCES.md`: provenance and exact source-blob identifiers for the principal inputs.
- `experiment.py`: dependency-free Python 3 program for exact finite-scale counting.
- `smooth_residues.csv`: simultaneous square-root-smoothness counts by residue pair, with predicted limiting densities and conditional frequencies.
- `bin_decoupling.csv`: exact total-variation distances between the empirical marked-bin law and its empirical unmarked marginal times uniform residues.

## Main deduction

For each fixed pair of moduli r,s >= 2, the normalized ranked prime-factor sequences of n and n+1 and their total prime-factor counts modulo r and s converge jointly to two independent PD(1) partitions and independent uniform residue marks. More generally, for every fixed shift and fixed finite collection of arbitrary moving large-prime bins, the marks decouple in total variation. The paper proves the needed triangular-array correlation by extending the weighted divisor-graph argument of OpenAI/math family 007, then uses the unmarked joint bin law already proved in family 012.

## Reproduction

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in this directory. The included PDF was compiled and all twelve page layouts visually checked.

Run `python3 experiment.py` to reproduce the CSV files at scales 10,000, 100,000 and 1,000,000. Every sample consists of n=1,...,x-1; all prime factors of both arguments are at most x. Smoothness uses the exact integer threshold floor(sqrt(x)); the bins use exact integer cube-root cutoffs. The code checks trial-division factorizations up to 1000, count conservation, and the parity Fourier-inversion identity. Counts and TV fractions are exact; decimal columns are rounded by Python floating-point conversion. The experiments illustrate finite-size behavior; they neither prove the limit nor quantify its convergence. No external dependencies are needed.

## Status and scope

The three requested repositories were surveyed via GitHub. Only the two OpenAI papers are substantive premises of this deduction; the Anthropic and AxiomMath results are not needed. No undecidability results are used. No Lean formalization of the new deduction or independent kernel check of the upstream proof was carried out. Related recent work was found; publication priority has not been established. The note makes no effective rate, growing-modulus, or higher-order Chowla claim.
