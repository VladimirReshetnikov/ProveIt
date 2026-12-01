# Compact octic universality with index one

**December 1, 2026.** Research manuscript extending the ProveIt theorem collection. The geometric construction is unconditional (using standard classical results on quadratic forms, elimination, and resolution). The undecidability consequence adopts the user's requested premise that OpenAI family 004 is correct.

## Main advance

One effectively constructed integer equation of degree eight defines a smooth geometrically integral affine variety with compact, analytic, positively curved real locus arbitrarily close to a sphere, integral points at every finite prime, and closed points of degrees 2 and 3. Its rational points exist exactly when an arbitrary input polynomial has rational solutions. In the nonempty case each source solution has infinitely many lifts. This improves degree twelve to eight under the compact, smooth, locally soluble promises, and replaces the known-point promise of the earlier near-round octic theorem with actual rational-point existence undecidability. The manuscript also gives a smooth projective variant and an optional stronger conditional fixed-dimension remark.

## Files

- `paper.tex` — complete LaTeX proof, including scale selection, comparisons, dependencies and research questions.
- `paper.pdf` — compiled manuscript.
- `verify.py` — executable exact finite checks, circuit and compactification compiler, modular and rational witnesses, explicit geometric estimates, and exact algebraic tests on a toy polynomial.
- `verification.txt` — output from the executed verification script.
- `SOURCES.md` — inspected source paths, version identifiers, and scope.
- `SHA256SUMS` — checksums for the preceding files and this README.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python verify.py
sha256sum -c SHA256SUMS  # run before recompilation if checking the original package
```

Python requires SymPy (`python -m pip install sympy`). The script tests the selector modulo prime cubes for all 168 primes up to 1000, constructs rational and modular compact lifts, checks the exact gate identity, and tests the two algebraic conditions on a toy polynomial. It does **not** run the potentially expensive full Groebner and real quantifier-elimination scale selection on the compiled examples, implement a resolution engine, or prove the theorem by a proof assistant. Their terminating algorithm and correctness proof are in the manuscript. The radius is three in the integral model; rescaling to unit radius preserves rational and local field points but not necessarily integral points at three. Good reduction at every prime and trivial Brauer obstruction are not asserted. No upstream theorem was independently verified, and priority has not been established.
