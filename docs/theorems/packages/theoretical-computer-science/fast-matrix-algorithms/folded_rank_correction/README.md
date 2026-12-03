# From low-rank matrix-product verification to exact error correction

Research note, 2 December 2026.

## Deliverables
- `paper.tex`, `paper.pdf`: nine-page proof with the backend-independent decoder, conditional square/rectangular exponents, source comparison, and limitations.
- `check.py`: exact reference implementation of causal pivot decoding, errors-and-erasures moment recovery, and dyadic convolution scheduling. Uses modular arithmetic and naive polynomial kernels for transparent small-case verification.
- `check-results.json`: recorded output of the checker (851 cases).
- `sources.md`: inspected repository paths and source identifiers.

## Reproduce

```sh
python3 check.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The proof of the factor decoder does not require the recent rectangular-multiplication claims. The numerical correction exponents do: the exact rectangular algorithm bound is Input R in the cited ProveIt package. There is no bit-complexity, stability, formal verification, or matching lower-bound claim for promised correction. The reference implementation does not implement the fast multiplication or FFT backend. Classical folded rank-metric recovery and diagonal decoding predate this work; the note proposes a faster scheduled update bound and its use for implicit matrix-product correction, not an exhaustive priority claim.
