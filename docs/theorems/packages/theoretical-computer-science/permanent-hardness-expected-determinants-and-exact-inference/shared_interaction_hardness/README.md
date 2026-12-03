# One shared stochastic interaction retains superpolynomial arithmetic complexity

Research derivation, 3 December 2026.

## Contents

- `paper.tex` and `paper.pdf`: complete manuscript and compiled PDF.
- `verify.py`: standard-library Python exact numerical checks of the signed-tag reduction, all-field rigidification, stochastic lift, positive rational pencil and Eulerian cycle expansion.
- `checks.txt`: recorded successful output from the checks.
- `sources.md`: consulted sources and dependency/novelty audit.
- `SHA256SUMS`: integrity hashes for the files above.

## Reproduce

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS # check the delivered files before rebuilding the PDF
```

The exact lower bounds assume the grid circuit lower bound in OpenAI family 379.2, as requested. All transfer identities and the approximation estimates are proved in the paper. The finite tests are illustrative, not a formal proof or an independent verification of the premise. No literature priority is claimed. No repository changes were made.
