# Sparse four-cycle counting and all-edge sensitivity

Research note, December 1, 2026.

## Result

Under the rectangular matrix multiplication formula stated in OpenAI result families 107 and 379, a deterministic algorithm counts weighted non-induced four-cycles, all edge and vertex participations, Hessian-vector products, and marked-edge histograms in O_epsilon(m^((13-sqrt(19))/6 + epsilon)) word time for polynomially bounded integer weights. The exponent is 1.4401835094098877..., versus 16/11 = 1.454545... from the documented square-exponent substitution at omega=9/4. The permutation-pattern corollary uses a published reduction. The theorem treats arbitrary signed integer weights with explicit bit-cost accounting. Isolated vertices and larger vertex identifiers have separate input/output costs.

## Files

- `paper.tex`, `paper.pdf`: complete proof (9 pages), exact model, uniformity and bit-cost argument, comparison, limitations and further research questions.
- `verify.py`: exact small-instance implementation of the reduction, using naive dense matrix multiplication and a dual-number reverse differentiation tape. Includes all 1,024 labeled simple five-vertex graphs, additional random cases, and marked-edge evaluation checks.
- `verification.txt`: actual test output (2,648 value/gradient/Hessian-vector comparisons and 300 marked-edge polynomial evaluation checks).
- `exponents.py`, `exponents.txt`: exact rational bracket of the exponent root, numerical evaluation and exhaustive coverage check for all 81 class tuples.
- `sources.md`: source and dependency audit, links and blob SHA identifiers.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduce

Requires Python 3 (standard library only) and TeX Live with pdfLaTeX and common AMS/Latin Modern packages.

```
python3 verify.py
python3 exponents.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

The tests check the combinatorial and algebraic identities on finite inputs and do not execute or independently certify the upstream fast rectangular multiplication algorithm. A formal Lean proof of the new result has not been produced. The assumed rectangular theorem is the only new external mathematical premise. The result is a candidate research extension and an improvement over a specified published bound, not a verified priority claim or a practical speed benchmark.
