# Undecidability with finite integral loci on smooth rational schemes

Research note, 30 November 2026.

## Files

- `paper.tex` — complete mathematical manuscript (LaTeX).
- `paper.pdf` — compiled, eight-page manuscript.
- `check_gadgets.py` — standard-library Python finite checks and a general polynomial-to-quadratic-system compiler.
- `example_quadratic.json` — a generated example of the compiler output, for the polynomial f(T,x)=x²-Tx with T=2; each equation is a sparse list of [coefficient, list of variable names] terms (repeated names denote powers).
- `verification.txt` — recorded output of the regression checks.

## Reproduction

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 check_gadgets.py
```

The first theorem assumes the single-fold representation theorem in OpenAI's family 242, and the separate rational-point theorem assumes the rational Hilbert tenth problem result in family 004, as requested. All additional reductions are proved in the manuscript. The universal polynomial furnished by family 242 is used existentially; no numerical dimension bound or expanded universal coefficients are claimed. The Python script checks finite examples and local constructions and is not a proof checker for the two upstream theorems or a formal proof of the new results. No literature-priority certification is claimed. No thermal-equilibrium argument is used.
