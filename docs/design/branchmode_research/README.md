# BranchMode: Real-Time Fully Persistent Exact Range Mode

Research package, 3 December 2026. The paper proves a conditional deterministic worst-case time bound for online point assignments and exact range-mode queries on arbitrary retained versions of a fixed-length array. The exponent is `(62-sqrt(977))/47 = 0.654106399655839...` under the rectangular multiplication law in ProveIt. The square-only premise gives `61/93`; an unconditional fallback gives a soft-O(n^(2/3)) bound.

## Contents

- `paper.tex`, `paper.pdf`: self-contained LaTeX manuscript and compiled 13-page article; proofs, complexity optimization, prior-art comparison and bibliographic links.
- `branchmode.py`: reference implementation, with path copying and branch-safe checkpoint scheduling. Uses an explicit sorted-list oracle, not the theoretical fast min-plus oracle.
- `verify.py`, `verification.json`: deterministic regression suite and recorded results (3,060 assignments, 46,908 mode queries).
- `SOURCES.md`: source inventory and dependency boundaries.
- `SHA256SUMS`: integrity checks.

## Reproduce

Python 3.10+ with standard library only:

```sh
python verify.py
```

Rebuild the manuscript with a standard TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The code validates the new persistent reduction and scheduler. It does not demonstrate the conditional asymptotic speed of the imported oracle. The paper does not cover positional insertion/deletion, branch merging, concurrent operations, authenticated queries or version reclamation. The numerical improvement is relative to published bounds, not a lower bound on competing approaches or a certified priority claim. No repository has been modified.
