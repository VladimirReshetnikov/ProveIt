# LagRange: Dynamic Indexes for Pairwise Lag Distributions

Research note, December 3, 2026. Start with `paper.pdf`.

Given N dynamically changing vectors of nonnegative integer weights on D ordered positions, count all ordered coordinate pairs with lag in a specified interval, select exact weighted lag quantiles, report lag buckets, or select/report actual coordinate pairs. Self-queries and arbitrary adaptive operations are allowed. The main results assume the catalogued deterministic thin-product entry oracle AF-F14 and N >= D^18. Values are polynomially bounded in N, in a word-RAM model.

| Resource | Root-only index | Masked index (B ~ D^0.97) |
|---|---:|---:|
| Preprocessing and peak space | O(N² D^0.937) | O(N² D^0.96889) |
| Point assignment, amortized | soft-O(N D^0.563) | soft-O(N D^0.06) |
| Exact gap-interval count, worst case | O(D^0.437) | O(D^0.97) |
| Weighted lag selection, worst case | O(D^0.437 log(2D)) | O(D^0.97 log(2D)) |
| Lexicographic weighted pair selection | soft-O(D) | soft-O(D^0.97) |
| Report k distinct pairs | soft-O(D+k) | soft-O(min(D,(k+1)D^0.97)+k) |

The root-only index saves a factor D^0.063 in preprocessing and space versus literal buffered lag tables at matching stated update/query budgets. The masked index saves a factor D^0.06111 against literal masked tables, and D^0.03111 even versus the unmasked explicit table. Section 6 also compares the bound with a specialization of the published STACS 2024 general gapped-intersection reporting guarantee. These are comparisons to specified upper bounds and architectures, not universal lower bounds. The general mask-size and residual-budget tradeoff and a label-range aggregation compiler are proved in the paper.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical paper, proofs, assumptions, bounds, comparisons and research questions.
- `lagrange.py`: exact mutable reference implementation, including masked and range-aggregate extensions, packed integer convolution, bridge logic and two substitute frozen backends.
- `verify.py`, `verify_masks.py`: seeded exact differential and exhaustive checks.
- `verification.json`, `verification_masks.json`: recorded successful runs (433,283 check groups altogether).
- `check_exponents.py`, `exponents.txt`: exact rational arithmetic for displayed comparisons.
- `SOURCES.md`, `PROOF_AUDIT.md`: provenance and scope of verification.
- `Makefile`, `SHA256SUMS`: build and integrity verification.

## Reproduce

Python 3.10+ standard library and a typical pdfLaTeX installation (AMS, Latin Modern, microtype, geometry, booktabs, tabularx, xcolor, enumitem, hyperref).

```sh
sha256sum -c SHA256SUMS
make check
make pdf
```

The tests deliberately run tiny instances and use exact direct-scan or explicit-table substitutes for the imported compressed oracle; they are not benchmarks of the theoretical exponents. The `max_dirty` activity counter is summed across individual runs, not the global maximum. The paper's new proofs are not machine-checked or peer-reviewed. The design is ephemeral (not fully persistent); update costs are amortized, not worst-case. The upstream result is assumed as requested. The source review is targeted and worldwide novelty is not certified. No GitHub files were changed.
