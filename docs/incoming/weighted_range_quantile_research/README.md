# Exact all-pairs orthogonal path queries and bottleneck quantiles

Research derivation dated December 1, 2026. The premise is the rectangular matrix multiplication upper bound of OpenAI family 379, taken as correct per the task. The earlier related upper bound by Uznański is also sufficient.

## Contents

- `manuscript.tex`: complete LaTeX research note and proofs.
- `manuscript.pdf`: compiled 9-page manuscript (page count may vary with TeX environment).
- `reference.py`: executable, exact small-instance algorithms for the independent orthogonal weighted intersection oracle and the shared scalar threshold/quantile oracle. The multiplication engine is a naive integer matrix product, not the assumed fast matrix multiplication algorithm.
- `test_reference.py`: seeded checks against direct enumeration, including negative weights, repeated capacities, both min/max orders, and invalid ranks.
- `test_results.txt`: recorded test output.
- `exponents.py`, `exponents.txt`: reproducible exponent arithmetic.
- `sources.md`: source statements, provenance, and related work.
- `Makefile`: reproduction commands (Python 3 and pdfLaTeX required, no additional Python dependencies).
- `SHA256SUMS`: integrity hashes for these files.

## Reproduce

```
python3 test_reference.py
python3 exponents.py
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
```

The mathematical complexity bounds refer to the algorithm in the proofs, with a finite fast bilinear scheme obtained from the assumed theorem. The reference implementation tests the combinatorial reduction only; it is not a performance benchmark, and its multiplication routine is not asymptotically fast. The proof is human-readable and has not been formalized in Lean. The manuscript makes no priority claim and no improvement claim for the ordinary max-min extremum under the same multiplication bound.
