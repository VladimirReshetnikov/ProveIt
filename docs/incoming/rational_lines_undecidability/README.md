# Locally ubiquitous lines, globally undecidable lines

## Contents

- `paper.tex` and `paper.pdf`: full theorem statements, proofs, limitations, and further questions.
- `construction.py`: effective Veronese/quadratic compiler, quartic graph and octic constructors, chart inverse, and modular local certificates.
- `verify.py`: exact symbolic and exhaustive small finite-field tests of the compiler; representative global and local line certificates.
- `verification.txt`: captured test output.
- `SOURCES.md`: exact upstream source paths and scope of imported results.

The theorem is conditional on the stipulated correctness of OpenAI family 004 (rational Hilbert tenth problem and its Turing degree), with Poonen's published effective transfer. The new proofs are human-readable, not Lean-formalized; the finite checks are not a substitute for those proofs. Priority has not been established. No repository was modified.

## Reproduce

From this directory, with Python 3 and SymPy installed:

```sh
python verify.py
python construction.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

For a projective input with homogeneous integer equations, use `compiler(T, forms)` from `construction.py`. It returns the quadrics, the quartic form `F`, the graph equation `quartic`, and the rigid equation `octic`, along with their variables. The construction is effective but may be very large; it is not optimized. The two outputs are affine, not claims about smooth projective hypersurfaces. The octic model is not smooth in characteristic two except where the Jacobian criterion supplies a smooth point (in particular the origin).
