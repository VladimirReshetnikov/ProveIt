# Hot-endpoint compressed snapshots

Research paper, December 3, 2026. See `paper.pdf` for the theorem statements, proofs, comparison and references.

The data structure maintains exact entries of `A diag(w) B` under arbitrary assignments to either matrix and to the shared weight vector. For `D <= N^(1/18)`, assuming the catalogued AF-F14 static oracle, the mixed index has preprocessing and space `O(N^2 / D^0.063)`, local amortized update time `O(N)`, global amortized update time `O(N^2 / sqrt(D))`, and worst-case entry queries in `O(D^0.437)` time. The paper also provides a general oracle compiler, a worst-case uniform-update variant, an interval extension and a separately sourced stronger-oracle variant.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: standalone LaTeX source and compiled paper.
- `reference.py`: exact executable reference logic for mixed, lagged and range indices; uses a naive immutable product table instead of the upstream compressed oracle.
- `verify.py`, `verification.json`: standard-library-only deterministic test harness and recorded run. The lagged simulation checks activation and correction logic, not actual time slicing of the upstream algorithm.
- `SOURCES.md`: pinned source locations and dependency boundaries.
- `Makefile`, `SHA256SUMS`: build targets and payload checksums.

Run `python3 verify.py` to reproduce the recorded verification, or `make check` to compare it against the saved JSON. Rebuild the PDF with `make pdf` (pdfLaTeX with the standard AMS, Latin Modern, booktabs, tabularx, microtype and hyperref packages). Run `sha256sum -c SHA256SUMS` before rebuilding to verify the distributed payload.

The reference code is a correctness demonstrator, not an implementation or benchmark of the cited fast static oracle. The asymptotic theorems are proved conditional on the specified upstream results. The comparison is with the explicit-product buffered architecture at matching query budgets, not a universal lower bound or a claim of publication priority. No repository files were modified.
