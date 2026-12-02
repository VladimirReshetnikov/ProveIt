# Universal rational-point lifting through smooth octic hypersurfaces

Research note, 1 December 2026. The new lifting theorem is unconditional;
its rational undecidability consequence assumes OpenAI family 004, and its
fixed-dimensional finite/unique integral-point consequences assume family 242,
as requested. These upstream results are not independently certified here.

## Files

- `paper.tex`, `paper.pdf`: complete mathematical argument (8 pages).
- `compiler.py`: exact, terminating reduction from sparse integer polynomial
  systems to degree-eight hypersurfaces and quadratic complete intersections.
- `test_compiler.py`, `verification.txt`: reproducible finite exact tests.
- `examples/`: two sample inputs and their full compiled outputs.
- `SOURCES.md`: consulted repository locations and source identifiers.
- `requirements.txt`: tested SymPy version.

## Reproduce

From this directory, with Python 3 and SymPy installed:

```sh
python -m pip install -r requirements.txt
python test_compiler.py
python compiler.py examples/linear_input.json /tmp/lifted.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The input JSON has `nvars` and `polynomials`, a list of polynomials, each
represented by a list of `[integer_coefficient, exponent_vector]` terms.
The example `linear_input.json` encodes `u0 - 1 = 0`. Output includes variable
orders, sparse polynomial representations, the quadratic normal form,
chosen integer scaling, and unit-ideal tests. The compiler accepts at least
one original variable; a variable-free input can be padded with a dummy.
The implementation uses nonnegative arithmetic gates and checks graph
elimination symbolically. The smoothness search is exact over QQ and is
proved to terminate, but it can be computationally expensive for large inputs.

The tests check finite examples and the critical-value rejection branch,
not the general theorems or the upstream manuscripts. No Lean proof or
independent peer review of the new result is claimed. A targeted literature
search identified prior undecidability for smooth projective varieties;
the specific strengthening in this note is proposed as new, with priority
not established. The note concerns affine hypersurfaces; their projective
closures may be singular.
