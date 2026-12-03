# The square-root treewidth transition for full Laplacian inversion

Research extension dated 2 December 2026, using the ProveIt theorem collection and its `web` catalog.

## Main result

For connected n-vertex weighted graphs of treewidth at most k, full shifted Laplacian inversion and all-pairs effective resistance have optimal worst-case arithmetic exponent equal to that of multiplying an n-by-k matrix by a k-by-n matrix. This equivalence holds without the claimed numerical rectangular exponent, up to an arbitrarily small positive power loss. Grounded inversion obeys it for k >= 2; on a tree grounded inverse entries can be produced in linear arithmetic size because repeated output wires are free.

Assuming the exact catalogued rectangular matrix multiplication formula, if k = n^(alpha+o(1)) the full-output exponent is 2 for alpha <= 1/2 and 1+alpha+1/(4 alpha) otherwise. The lower bound holds for positive near-unit edge weights and arbitrarily well-conditioned shifted Laplacians, and even on the pathwidth class. The graphs may have high degree and need not be planar.

A second theorem removes the separator-depth logarithm in the earlier selected-output treewidth law: determinant, selected inverse entries on a bounded-width query union, and fixed inverse moments cost O_epsilon(n k^(5/4+epsilon)), conditional on the square exponent 9/4. Its boundary-recycling algorithm works with any square arithmetic upper exponent.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript, with proofs and references.
- `SOURCES.md`: precise repository locations, retrieved blob IDs, dependencies and overlap with earlier work.
- `code/verify.py`: independently computes small inverse jets by exact Gaussian-Jordan elimination, checks the rectangular product and resistance gadget, tests packed operations and separator/boundary recursion against direct rational inversion, checks tree formulas and exponent algebra.
- `code/make_figures.py`: regenerates the theoretical phase plot and paired-panel schematic.
- `figures/`: vector PDFs and PNG previews.
- `verification/checks.json`, `verification/run.txt`: executed deterministic reference test results.
- `verification/proof_audit.md`: scope and key proof checks.
- `SHA256SUMS`: payload hashes.

## Reproduce

Requires Python 3, SymPy (for exact checks), NumPy and Matplotlib (only for regenerating figures), and a standard pdfLaTeX installation with the packages listed in paper.tex.

```sh
python -m pip install -r requirements.txt
python code/verify.py
python code/make_figures.py  # optional; figures are included
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS     # checks original payload; rebuilds can alter bytes
```

The verification program uses slow exact reference arithmetic, not the imported fast multiplication algorithms. The proofs are human-readable mathematical arguments, not a newly Lean-checked development. The numerical phase theorem assumes the catalog statements as requested; no independent proof of them is claimed. Worldwide novelty has not been certified. No file in the GitHub repository was changed.
