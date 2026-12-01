# Arithmetic equivalence from small primes

Research note, 1 December 2026.

## Contents

- `paper.tex`: complete LaTeX manuscript (8 pages).
- `paper.pdf`: compiled manuscript.
- `modular_test.py`: illustrative modular arithmetic-equivalence tester and moment diagnostics. Python 3.8+ and SymPy required.
- `tests.txt`: actual output of the self-test in the working environment.
- `sources.md`: upstream statements and literature references.

## Reproduce

```
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python -m pip install sympy
python modular_test.py --self-test
python modular_test.py --f=1,0,-2 --g=1,0,-3 --limit=1000
```

Use `--full` to run the theoretical cutoff rather than the default capped scan; the bound is deliberately conservative and such a scan may be impractically large. The equality certificate is conditional on the admissible-field promise (all factors totally real or CM) and on the AxiomMath ERH input. A good-prime disagreement is independently sufficient to prove inequivalence. A capped scan with no disagreement is inconclusive. Numerical moment estimates in the Python code use floating point and are illustrations, not certified nearest-integer computations. The manuscript supplies the certified error analysis and a rational-precision prescription.

## Status

A mathematical derivation assuming the source ERH claim, as requested. The upstream proof was not independently audited or rebuilt, and the new manuscript is not Lean-formalized or peer-reviewed. The density bound 2/n^2 is due to Jiong Yang (2026); the contribution pursued here is its effective low-degree refinement, exact orbit moment recovery, and congruence-class variant. Literature-first priority is not certified.
