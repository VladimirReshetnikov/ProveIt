# Deterministic weighted threshold products below cubic time

Research package, December 2, 2026. Start with `paper.pdf` (10 pages) or `paper.tex`.

## Main results

Assuming the ProveIt web theorem AF-F16 (Alman–Vassilevska Williams, Corollary 31), the manuscript proves deterministic worst-case word-RAM time soft-O(n^2.9981532) for the following problems on polynomially bounded integer data:

- Full weighted equality and comparison products with arbitrary pair-dependent thresholds; signed weights and arbitrarily many genuine ties are allowed.
- Exact simultaneous weighted quantiles, with nonnegative weights and individually specified ranks.
- Shortest-path partition functions modulo any polynomially bounded integer modulus, all edge derivatives for arbitrary endpoint demands, and Hessian-vector products via truncated coefficient rings, for positive integer edge lengths.

After a reusable pivot certificate is computed, further equality evaluations with changed weight matrices take soft-O(n^2.9973) time. The paper also gives an O(n^2)-word streaming variant when the certificate need not be retained.

The novelty candidate is the constructive combination, its explicit deterministic batch exponent, reusable aggregation, and the gradient application. No priority claim is made for unweighted counting or ordinary shortest paths; related counting and randomized quantile results already exist. The modulus result is not exact rational betweenness or unrestricted bit-size path counting.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical proofs and limitations.
- `reference.py`, `test_reference.py`, `test_log.txt`: exact reference reductions and tests, using direct dot products instead of the assumed fast upstream index. Tests cover 32,768 carry triples, 120 certificate/equality/comparison cases, 40 quantile cases, and 30 path-gradient cases. The truncated-ring corollary is proved but not implemented in this reference.
- `check_exponents.py`, `exponent_log.txt`: rational logarithm interval certificates for the two imported parameter instantiations and the complexity arithmetic.
- `SOURCES.md`: source links, blob IDs, comparison with earlier work.
- `Makefile`: rebuild and rerun checks.
- `SHA256SUMS`: checksums of the payload files.

## Reproduction

Python 3 standard library only. For the PDF, a standard pdfLaTeX installation is needed.

```sh
python3 check_exponents.py
python3 test_reference.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS   # before rebuilding, for the distributed files
```

The tests verify the exact combinatorial reductions and certified exponents, not the performance of the imported oracle or an independent formal proof of the upstream theorem. The manuscript is not independently refereed and is not Lean-formalized.
