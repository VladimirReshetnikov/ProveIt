# Sharp Exponential Complexity Under Rowwise Compression

Research note, 2 December 2026.

## Files

- `row_code_complexity.tex` — complete mathematical paper with references.
- `row_code_complexity.pdf` — compiled eight-page paper.
- `verify.py` — exact finite tests (Python 3.10+; standard library only).
- `verification.txt` — observed test output.

## Reproduce

```sh
python3 verify.py
pdflatex -halt-on-error row_code_complexity.tex
pdflatex -halt-on-error row_code_complexity.tex
```

## Mathematical status

The two-way row-code simulation and the nilpotent coefficient test are proved in the paper. The sharp exponential lower bounds are conditional on the stipulated result of Yilin Liu, version 2, Theorem 1.1 (https://hexagonmath.org/2611.00994v2), catalogued in ProveIt `docs/theorems/web/hexagon_complexity_catalog.tex`, C04. No independent verification of the imported geometric lower bound or Lean formalization was performed. The exact tests validate the finite algebraic constructions, not asymptotic complexity. A targeted novelty check was performed, not an exhaustive survey. In particular the source already treats binary repeated-word lower bounds; this note concerns a distinct balanced permutation-word family and universal row-code transfer. The matrix ring result allows only scalar identity constants and ring arithmetic; it is not a lower bound for arbitrary entrywise algorithms.

Source snapshot for the catalog: blob SHA `ae5b0eff3dfa8c66ec0da52249b22a640444242e`.
