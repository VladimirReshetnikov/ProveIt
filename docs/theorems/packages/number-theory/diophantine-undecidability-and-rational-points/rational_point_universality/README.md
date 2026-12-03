# Rational-point universality on smooth, everywhere locally soluble affine hypersurfaces

Research note, 30 November 2026.

## Contents

- `paper.tex` — complete mathematical proof and discussion of scope and prior work.
- `paper.pdf` — compiled 10-page article.
- `compiler.py` — exact symbolic compiler (SymPy) for the quadratic circuit, single degree-eight hypersurface, and elimination-free quadratic alternative.
- `test_compiler.py` — finite implementation checks.
- `checks.txt` — actual test output.
- `requirements.txt` — Python dependency used in the checks.

## Reproduce

Run `python -m pip install -r requirements.txt` and `python test_compiler.py`. Build the article using `pdflatex paper.tex` twice. Python 3.10+ is recommended.

For the single-hypersurface compiler, call `compile_hypersurface(polynomials, variables)` on a list of SymPy integral polynomials and their input variables. The return value contains the quadratic circuit and a tuple `(u, lambda, G, H)` with the defining polynomial and the critical-value eliminant. Exact lexicographic Gröbner elimination can be very expensive, particularly after normalization. No polynomial-time or practical runtime guarantee is made. For a faster decision-preserving construction, call `selector_system(polynomials, variables)` followed by `explicit_quadrics(circuit)`. This variant introduces a multiplicative-group factor in the point set; unlike the main theorem it does not preserve point counts exactly or have a connected real locus.

## Assumption and verification status

The geometric transfer theorem is proved in the paper without assuming any new source result. The rational undecidability and exact Turing-degree conclusions assume the OpenAI family 004 theorem and its degree refinement, as requested. The integer undecidability analogue uses classical DPRM only. The upstream theorem is not independently verified here. The tests verify finite identities, local and extension witnesses on sample inputs, and three small critical-value elimination instances, not a complete Lean formalization or full Gröbner benchmark on the large normalized examples.

The other two repositories were inspected; their theorems are not necessary for this particular result. The main theorem is a proposed new combination of simultaneous restrictions; the limited literature search cannot certify novelty or priority. See the paper's prior-work section (Poonen 2009; Kriebel 2026).
