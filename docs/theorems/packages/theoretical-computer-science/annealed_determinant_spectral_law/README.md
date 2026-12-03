# A Spectral Law for Annealed Determinants

Research note, 2026-12-02. Strengthens the ProveIt package `rank_two_annealed_determinant` and uses the web catalog's OpenAI family 379.3 for the conditional lower bound.

## Results

For arbitrary real PSD matrices A_e and independent fair signs, the polynomial

```
Z(t) = E det(I + sqrt(t) sum_e xi_e A_e)
```

has a factorization `Z(t) = product_j (1 + theta_j t)`, with positive effective eigenvalues satisfying

```
max theta_j <= 4 ||sum_e tr(A_e) A_e|| + 2 (max_e tr A_e)^2.
```

The order of both terms is necessary in general. This gives an exact Poisson-binomial coefficient law and a deterministic relative FPTAS for arbitrary-rank, noncommuting weak updates whenever the bound is at most `m^(-gamma)` for fixed `gamma>0`. The precision exponent is `1/gamma`, up to polynomial input factors. The proof includes an explicit rational coefficient algorithm and a compression transfer to determinant-biased inverse entries. No recent lower bound is needed for these statements.

A new dense, genuinely noncommuting family has mean identity and every outcome between `(1-eta)I` and `(1+eta)I`. Its exact arithmetic complexity remains superpolynomial under the accepted web theorem, even when every direction has full rank. Its exact rational evaluation is #P-hard under polynomial-time Turing reductions independently of the new lower bound. The full-rank hardness statement allows a common positive perturbation as an input, rather than claiming hardness at every single fixed perturbation.

This is a scope generalization of the source, not an improvement of its specialized `O(n^2/epsilon)` diagonal approximation time or its single-query bit-hardness construction.

## Contents

- `paper.tex`, `paper.pdf`: complete manuscript and proofs (10 pages).
- `verify.py`: reference algorithm, independent sign and principal-minor enumerations, exact Sturm counts, and hardness-reduction checks.
- `verification.txt`: output of the successful run.
- `SOURCES.md`: catalog locations, fetched blob identifiers, literature, and scope.
- `requirements.txt`, `Makefile`: reproducibility.
- `SHA256SUMS`: checksums of delivered files, excluding itself.

## Reproduce

Python 3.10+ and SymPy (used only for exact Sturm root counting); pdfLaTeX and the packages listed in `paper.tex`.

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
python verify.py
make pdf
```

The reference code is not optimized for large inputs. The finite tests check exact identities and examples; they do not prove the spectral theorem, asymptotic complexity or source lower bound. The proof was not formalized in Lean, independently peer reviewed, or exhaustively checked for priority. The GitHub repository was read only.
