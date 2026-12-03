# SpectralJet

**Fully persistent weighted walk and zeta-function indexes** — research note, December 3, 2026.

The paper constructs a deterministic online data structure for length- and cost-marked ordinary and nonbacktracking walks on a fixed vertex set. Updates may branch from any historical snapshot. It uses a replay-safe two-scale persistent unit-matrix compiler over truncated bivariate polynomial rings and a vertex-sized reduction for asymmetric weighted nonbacktracking walks.

## Contents

- `paper.tex`, `paper.pdf`: self-contained 14-page paper, with proofs, comparisons, assumptions, and open questions.
- `spectraljet.py`: exact reference implementation of the persistent compiler and ordinary walk index.
- `nonbacktracking.py`: simple undirected and general weighted asymmetric nonbacktracking indexes.
- `verify.py`, `verify_nb.py`, `verify_weighted_nb.py`: independent differential tests and replay/space-accounting assertions.
- `verification.txt`: actual output from running the three test programs.
- `exponents.py`, `exponents.txt`: rational-parameter exponent computation and its output.
- `sources.md`: repository sources, prior work, and boundaries of the claims.
- `Makefile`: build and verification commands.
- `SHA256SUMS`: checksums of the delivered files other than the checksum file itself.

## Reproduction

Python 3.10+; no third-party Python dependencies. Run `make verify` (or the four Python verification scripts separately). The implementation works over prime fields, with a caller-supplied prime. All indices are zero-based. Run `make paper` with pdfLaTeX and the packages listed in the preamble to rebuild the PDF.

The reference code intentionally uses schoolbook polynomial and matrix arithmetic. It demonstrates correctness and the persistent checkpoint representation, not the running time of the assumed fast multiplication kernels. The main numerical bounds rely on the catalogued rectangular matrix multiplication upper bound; the paper also proves a weaker unconditional variant based on Strassen multiplication. The reductions are proved in the paper but have not been formally verified in Lean. The asymptotic improvements are against the explicitly specified comparable representations, not a claim of universal optimality or established publication priority.

## Main bounds

Let `T=(K+1)(C+1)` be the number of retained length/cost coefficients, `n` the number of vertices, and `U` the number of public edits. Under the imported rectangular upper bound, up to polylogarithmic factors and arbitrary fixed positive exponent slack for updates, the index achieves:

- amortized branching update: `T n^1.309982`;
- worst-case endpoint series query: `T n^1.3096`;
- stored global coefficient query: constant time;
- retained space: `O(T(n^2 + U n^1.1935))`.

In nonbacktracking mode, self-loops are excluded. Exactness is over the specified field; integer bit complexity is not claimed. No merging or deletion of versions is provided.
