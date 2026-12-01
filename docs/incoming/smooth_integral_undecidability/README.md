# Undecidable finite integral-point sets on smooth rational quintic hypersurfaces

A research note dated November 30, 2026, based on the single-fold Diophantine representation theorem from OpenAI Math, family 242. The upstream theorem is assumed correct as requested. The proof of the new reduction is in `paper.tex` / `paper.pdf`.

## Contents

- `paper.tex`, `paper.pdf`: eight-page mathematical argument, with theorem statements, proof, limitations and further research questions.
- `compiler.py`: standard-library Python compiler from sparse polynomial coefficients to a quadratic gate system, reciprocal graph hypersurface and equivalent quadratic complete intersection; includes finite test harness.
- `sample_polynomial.json`: example polynomial `(K-E)^2 + (U-1)^2` (not a universal single-fold polynomial).
- `sample_system.json`: output of the compiler on this example, with fixed parameter and coordinate names and all equations in symbolic form.
- `test_results.txt`: output of the executed tests.
- `sources.md`: source links, retrieved blob identifiers and dependency status.

## Reproduce

```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python compiler.py --self-test
python compiler.py sample_polynomial.json --output regenerated.json
```

The JSON input specifies `witnesses` and a list of terms with integer coefficient `c` and exponent vector `exps`, in order E, K, U1, ..., Ur. The selector parameter B is introduced by the compiler; B=0 excludes the default point and B=1 includes it. The symbolic expressions use `^` for exponentiation, not Python's XOR operator.

The new result is an existence theorem for a fixed family: numerical coefficients for the universal polynomial P representing the halting-time relation were not extracted. The compiler is implemented and tested on illustrative finite-section inputs. Neither the new proof nor the source theorem was independently kernel-checked in this work. No first-in-literature claim is made. The paper concerns integral points of a specified integral model, not the undecidability of rational-point existence, and does not involve thermal equilibrium.
