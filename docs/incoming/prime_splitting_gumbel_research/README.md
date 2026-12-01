# A Gumbel law for collecting all simultaneous prime-splitting patterns

Research note, 30 November 2026. The theorem is conditional on the correctness of the two recent repository claims, as stipulated in the research request. No new famous conjecture is claimed solved; priority is unverified.

## Contents

- `prime_splitting.tex` — complete mathematical manuscript and bibliography.
- `prime_splitting.pdf` — compiled manuscript.
- `verify.py` — independent finite symbolic and modular computations, using SymPy.
- `local_counts.csv` — exact counts and local probabilities for all primes through 251; includes the rational limiting completion CDF for one field.
- `verification.txt` — actual output of the finite verification script.

## Reproduce

Use Python 3.10+ with SymPy installed and a normal TeX Live distribution with AMS packages, geometry, hyperref, microtype, needspace and booktabs.

```
python verify.py
pdflatex -interaction=nonstopmode -halt-on-error prime_splitting.tex
pdflatex -interaction=nonstopmode -halt-on-error prime_splitting.tex
```

The script overwrites `local_counts.csv`; all its probability calculations are exact rational arithmetic. The printed decimals are only rounded presentations of exact fractions. The code tests finite identities, not the imported or asymptotic theorems. The new proof is not Lean-formalized.

## Dependencies and provenance

GitHub connector inspection on 2026-11-30:

- https://github.com/openai/math/blob/main/lean/docs/020.md — blob `a7375a7bfb57399b2ae594429ab921269f1f2405`. Supplies squarefree-values density with its Euler product for irreducible quartics.
- https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean — blob `1c51bd49311f6a23690c9d8a4d2de4bff6c333cc`. Supplies the totally real Dedekind-zeta nonvanishing theorem under its stated literature inputs.
- https://github.com/anthropics/formal-math/blob/main/README.md — blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`. Surveyed; not used as a mathematical dependency.

Classical dependencies and related work are listed in the manuscript. The paper makes only an iterated-limit claim (parameter bound first, number of fields second), and does not give a uniform rate for the squarefree-values theorem. It does not establish priority across the full literature.
