# Beyond the square-root barrier

Research note, 30 November 2026.

## Contents

- `coin_degree.tex` — complete LaTeX manuscript (8 pages).
- `coin_degree.pdf` — compiled manuscript.
- `check_identities.py` — standard-library exact rational and integer checks of the finite identities used in the proof, plus an optional exhaustive odd-gate search.
- `checks.txt` — output from the default test run.
- `sources.md` — upstream dependencies and provenance.
- `Makefile` — repeatable build and checks.

## Main contribution

Assuming the reported Gopalan–Servedio square-root degree counterexample theorem from OpenAI/math family 192, this note proves an exact-degree exponent for biased-coin testing that is strictly less than two, with matching exponent lower bound, fixed-noise invariance, an entire scaling profile, and superlinear output Fisher information relative to degree. The exponent is characterized by a supremum over odd Boolean gates but is not evaluated numerically. The primitive gate model permits arbitrary finite arity, and a supergate receives a single output flip. The result concerns exact real degree, not sample count or physical elementary-gate complexity.

## Reproduce

Run `make` with Python 3 and pdfLaTeX (standard AMS packages, lmodern, hyperref, geometry, microtype). Alternatively:

```
python3 check_identities.py
pdflatex -interaction=nonstopmode -halt-on-error coin_degree.tex
pdflatex -interaction=nonstopmode -halt-on-error coin_degree.tex
```

Optional illustrative small search: `python3 check_identities.py --search 1 --max-n 4`. The unbounded search, without `--max-n`, is only theoretical: it enumerates all odd tables in increasing arity and may be infeasible even at small arity. No square-root-violating witness was found or claimed in this delivery. The default test exercises all truth tables up to three variables, and all nonconstant pairs of two-variable gates. Finite tests do not replace the mathematical proof.

## Status

The upstream theorem is taken as correct as stipulated. No independent Lean replay was conducted; the new proofs are human-readable and not formalized. A targeted literature search did not establish priority. This is a new deduction developed in this session; not a claim of resolving another recognized named conjecture or of a peer-reviewed breakthrough.
