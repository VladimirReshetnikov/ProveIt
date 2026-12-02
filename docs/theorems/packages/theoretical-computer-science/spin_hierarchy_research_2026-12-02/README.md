# Fixed-interaction spin models and the Valiant hierarchy

December 2, 2026. Research manuscript derived from ProveIt.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript and compiled 12-page PDF.
- `verify.py`: standard-library Python reference compiler, exact factor-elimination evaluator, gadget checks, finite-characteristic checks, interpolation and correlation-decay checks.
- `checks.txt`: recorded output from `python3 verify.py`.
- `sources.md`: dependency and novelty audit.
- `SHA256SUMS`: integrity hashes for the other files.

## Reproduce

```
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Python program takes numerical table entries as input; the manuscript describes the corresponding symbolic affine substitutions. Its finite checks are not proofs of the imported asymptotic lower bounds. No Lean development or independent source-proof replay is included. The new claims are conditional on the specified catalogued source theorem, with the approximation and compiler proofs independent of it. No assertion of literature priority is made.
