# A truly subcubic index for exact weighted quantiles of pairwise matrix sums

Research note, December 1, 2026.

## Result

Assuming the selected-entry data structure in Alman–Vassilevska Williams (2026), Corollary 26, the note proves a static real-RAM index with preprocessing time and space soft-O(n^(3-7/3000)). It supports exact weighted rank selection, interval masses, and interval-conditioned sampling for sums A[i,k]+B[k,j], with nonnegative polynomial-size integer weights U[i,k]V[k,j]. Every query answer is correct on every preprocessing tape. With probability at least 1-n^(-12) for a fixed input, all adaptive queries simultaneously have soft-O(n^(1-7/3000)) time; otherwise each query is still exact and takes soft-O(n). The integer-input bit-cost refinement and the preprocessing/query tradeoff are stated in the note.

## Contents

- `quantile_product.tex` — complete mathematical proof and references.
- `quantile_product.pdf` — compiled 11-page paper.
- `reference.py` — exact functional prototype, using ordinary dot products instead of the asymptotically fast selected-entry engine. It uses a lazy cache for small tests; the mathematical algorithm eagerly builds all rank oracles.
- `test_log.txt` — actual test output, including forced fallback.
- `check_exponents.py` — exact rational arithmetic checks of all exponents.
- `exponent_log.txt` — actual output of that script.
- `SOURCES.md` — primary premise and scope of repository inspection.
- `SHA256SUMS` — integrity hashes for the files above.

## Reproduce

Python 3, standard library only:

```sh
python3 reference.py
python3 check_exponents.py
```

To rebuild the paper, use a TeX distribution with standard LaTeX packages:

```sh
pdflatex -interaction=nonstopmode -halt-on-error quantile_product.tex
pdflatex -interaction=nonstopmode -halt-on-error quantile_product.tex
```

The code tests the reduction's correctness for small exact rational instances, not the imported algorithm, nor actual asymptotic running time. The theorem is a new candidate extension under the accepted upstream premise. It has not been independently refereed or formalized, and priority is not asserted. The static weighted order-statistic problem differs from specialized min-plus multiplication; the exponent is not presented as a min-plus record. See the paper's final section for detailed limitations and further research questions.
