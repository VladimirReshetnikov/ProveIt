# Simultaneous primitive roots on compact rational tori

Research note, 30 November 2026.

## Contents

- `rotation_primes.tex` — self-contained LaTeX manuscript, with full algebraic and analytic arguments except for explicitly cited standard results and the imported AxiomMath theorem.
- `rotation_primes.pdf` — compiled manuscript.
- `verify_rotations.py` — Python 3 standard-library numerical check of finite-field group orders, the quadratic obstruction, finite product identities, and empirical simultaneous generation frequencies.
- `numerical_results.txt` — output of the verification script with its default arguments (prime count cutoff 200,000; numerical product cutoff 1,000,000).
- `SOURCE_NOTES.md` — source and novelty notes.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error rotation_primes.tex
pdflatex -interaction=nonstopmode -halt-on-error rotation_primes.tex
python3 verify_rotations.py
```

The source theorem (A) is accepted under the user's instruction. The new proof is a classical deduction, not a Lean development. The computational check is illustrative and cannot establish a prime-density asymptotic. A literature search established prior conditional one-point torus results; priority of the general simultaneous theorem or explicit Gaussian product in the conditional literature is not certified.
