# Exact meet-in-the-middle recombination for integer polynomials

Research note, 2 December 2026. Dense univariate integer coefficients, classical deterministic bit complexity, signed content left as an integer unless explicitly factored.

## Results

* A lattice-free deterministic reconstruction algorithm from a squarefree factorization modulo a good prime. For degree `n`, height bit length `b`, `r` modular factors, and smallest modular degree `d`, its bit-time bound (including lifting) is soft-O((r+1) 2^ceil(r/2) n^2/d (b+n+log p)). The space bound omits the factor r+1. The local factorization stage is additional. Catalogued family 142.1 supplies a deterministic bound polynomial in n and log p.
* An exact resultant gap, strengthened by a local-degree norm divisibility bound; a single deterministically constructed cyclic bucket shift; and complete-block recovery without enumerating the Cartesian product of matching lists.
* An explicit uniform good-prime search bound. The standard problem has optimal height exponent one for fixed degree, up to logarithmic factors. The unrestricted joint degree/height optimum is **not** determined.
* If content must itself be factored into primes, integer factorization is a necessary additional problem, even at degree one.

## Contents

- `paper.tex` / `paper.pdf`: full proof, complexity accounting, comparison, limitations, and references.
- `verify.py`: executable reference implementation of the new recombination and exhaustive checks against independent exact factorization.
- `verification.txt`: recorded successful run, including 160 random squarefree cases, 6 named cases, 4 general cases, and the 20-linear-factor stress test.
- `SOURCES.md`: repository paths and blob/tree identifiers from the targeted GitHub inspection, plus literature.
- `Makefile`, `requirements.txt`: reproduction commands.
- `SHA256SUMS`: checksums of the delivered files (not including itself).

## Reproduce

Python 3.10+ and SymPy 1.14.0; LaTeX with `pdflatex`, lmodern, and the standard packages imported by the paper.

```sh
python -m pip install -r requirements.txt
python verify.py
make pdf
sha256sum -c SHA256SUMS  # before regenerating the PDF
```

The reference implementation is for exactness testing, not measurement of the theoretical bit bound. It uses SymPy for finite-field factoring, Hensel lifting, squarefree decomposition, and the independent integer-factorization oracle; the new bucket and partition algorithms are implemented in the script. It does not implement the accepted catalogue prime-field theorem. The `matching_pairs` statistic is computed as a sum of products of bucket sizes; the stress case does not enumerate those pairs.

Theoretical core conditional only where the catalogue factoring subroutine is invoked; the reconstruction given local factors is independent of the recent claims. This is a research proposal with a mathematical proof, not a formally verified or peer-reviewed publication. A targeted prior-art search does not certify absolute novelty. No repository files have been changed.
