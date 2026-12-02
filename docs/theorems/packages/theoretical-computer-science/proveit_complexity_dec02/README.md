# Exact exponents for block tensor networks and improved fine-grained bounds

Research derivation, December 2, 2026. Start with `paper.pdf` (13 pages).

The paper accepts the catalogued inputs exactly as stipulated in the request. It proves an unconditional articulation composition law relative to the (possibly unknown) exponents of individual blocks, and an explicit classification conditional on the catalogued exact rectangular matrix multiplication theorem. It also gives a separate rational-parameter improvement of the Anthropic fine-grained reduction, conditional on its thin-product and reduction theorems.

## Main results

* A fixed graph constructed by attaching connected blocks at one vertex has contraction exponent equal to the maximum of the local input-size exponent and the contraction exponents of its blocks. No separability is required of the tensors at articulation vertices.
* A cycle with bond exponents `a_i` and minimum `m` has exact exponent `max_i omega(a_i,a_{i+1},m)`. This classifies the full product of arbitrary fixed-length rectangular matrix chains (length at least two) as well.
* A multi-theta block has two hubs joined by internally disjoint paths, with a fixed width along each path. Let `A` be the sum of path exponents and `a` the largest exponent of a path with at least one internal matrix. Its exact exponent is `A+a^2/(4(A-a))` for `a <= 2A/3`, and `2a` otherwise; with no internal matrices it is `A`. The threshold is input-linear in the exponent sense. For `r` unit-weight paths with at least one internal matrix the exponent is `r+1/(4(r-1))`.
* The joint scalar, all local environments (gradients), and Hessian-vector product have the same exact exponent. A fixed-base recursion gives deterministic integer-input upper bounds, with a stated bit-cost ledger.
* Exact Triangle: soft-O(n^(3-0.001854021)), hence O(n^2.998146), with polynomially bounded integer weights. Deterministic 3SUM: O(n^1.99908); min-plus products and directed APSP without negative cycles: O(n^2.99939); zero-weight fixed-size k-clique: O(n^(k-0.001854 floor(k/3))). These are refinements of the detailed catalogue's integer bounds, not a claim to supersede every specialized algorithm.

## Contents and reproducibility

- `paper.tex`, `paper.pdf`: complete mathematical manuscript with proofs, model, assumptions, examples, limitations, references and further research questions.
- `verify.py`: standalone Python 3 standard-library reference contractions, independent enumeration, exact rational phase-law checks and certified logarithm intervals for the fine-grained parameters.
- `verification.txt`: actual recorded verification output.
- `sources.md`: precise source provenance, comparison and scope.
- `Makefile`, `SHA256SUMS`: rebuild and integrity checks.

Run `python3 verify.py` and `make pdf` from this directory. The PDF requires ordinary pdfLaTeX with AMS packages, Latin Modern, geometry, microtype, enumitem, booktabs, xcolor and hyperref. No network access is necessary to rebuild or test the packet. Verify the delivered bytes first using `sha256sum -c SHA256SUMS`.

The finite checker does not implement the imported fast matrix multiplication or thin-product algorithms. It validates the new reductions and parameter inequalities on exact arithmetic. The asymptotic deductions are mathematical proofs, not newly machine-checked Lean proofs; the upstream claims were assumed rather than independently verified. The exact-exponent results concern fixed topology, increasing bond dimensions, and division-free formal arithmetic circuits; no bit-complexity lower bound is inferred. The priority screen is targeted, not exhaustive. No repository modifications were made.
