# Dimension hierarchies for tensor conversion

Research note, 1 December 2026.

## Contents

- `paper.tex`: self-contained LaTeX manuscript with complete derivations.
- `paper.pdf`: compiled manuscript.
- `verify.py`: dependency-free Python 3 finite sanity checks.
- `verification.txt`: captured successful run.
- `sources.md`: source audit and limitations.
- `SHA256SUMS`: checksums of the five files above.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
sha256sum -c SHA256SUMS
```

The checksums validate the delivered bytes; a locally rebuilt PDF may have a different timestamp. The finite checks enumerate small partitions, compare graph cut capacities with a separate integral-flow implementation, verify word/type expansions and path bounds, and verify explicit cube parameter arithmetic. They are not Lean formalization, verification of the upstream result, or a replacement for the proofs.

## Summary

Theorem 2.2: for any fixed number of groups k, Euclidean test dimension d, and positive epsilon, explicit integral tensors pass exact one-copy grouped restrictions and all d-dimensional Euclidean prices, but full conversion rate is below epsilon. Theorem 3.2: strict separation between dimension d and d+1 with d+2 parties; every proper grouping succeeds at unit asymptotic rate. Theorems 4.1–4.2: exact finite and asymptotic single-pair extraction rates for graph-tensor alternatives. Theorem 5.1: path family with exact rate s/m + log_q binomial(m,s), but one-copy restriction under every grouping into at most s+1 parties.

Results relying on Euclidean spectral prices are conditional on the accepted November 24, 2026 upstream theorem. The single-pair graph extraction formula is proved directly. Novelty is a candidate research contribution; no comprehensive priority claim or independent review is made.
