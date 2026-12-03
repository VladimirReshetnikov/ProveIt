# Exact contraction exponents beyond constant-width theta networks

Research note, December 2, 2026. Start with `paper.pdf` (10 pages).

The paper addresses further research question 1 in the ProveIt package `proveit_complexity_dec02`: what happens to the exact multi-theta exponent when dimensions vary along a path?

## Results

* The exact exponent of each weighted cycle obtained by transmitting minimum-width labels on all other paths gives a lower bound against unrestricted division-free formal arithmetic circuits. The maximum of these bounds and the input-size exponent is denoted B.
* Two-sided contraction at a minimum edge of every path gives an upper bound U. For any prescribed set of minimum cuts, greedy minimax scheduling is optimal among serial independently compiled half-path schedules. Each isolated nonempty half-path has an exact exponent, not merely a heuristic matrix-chain cost.
* For arbitrary profiles, B <= c <= U <= min(9L/8, B + max_h(D_h - d_h)), where L is the input exponent, D_h is the total endpoint surplus at hub h, and d_h is its largest individual surplus.
* Equality c=B holds if at most one incident endpoint per hub exceeds its path minimum. More generally it holds if at most one oversized endpoint per hub fails the harmonic inequality in the paper. The criterion admits arbitrarily many oversized endpoints and arbitrary interior profiles.
* With r-1 direct unit-weight paths and one path of weights (1,t,1), r>=3 and 0<t<=1, the exact exponent is r + max(0,rt-r+1)^2/(4(r-1)t), with a sharp input-linear threshold t=(r-1)/r while both hub sizes remain unchanged.
* Block gluing, all local environments, a Hessian-vector product, and deterministic integer upper bounds follow.

The sole nonclassical premise is the exact rectangular matrix-multiplication identity declared in OpenAI family 379, accepted under the user-specified assumptions. The previously catalogued cycle result is re-proved in the manuscript for completeness. No claim is made to solve the general variable-width question: the explicit three-path (1,9/10) profile has a remaining interval [3,2209/720]. This is a conditional result in the formal arithmetic model with fixed topology and positive fixed weights. No bit-complexity lower bound or independent confirmation of the upstream theorem is claimed. Targeted novelty screening does not certify historical priority.

## Files and reproduction

- `paper.tex`, `paper.pdf`: full paper, proofs, examples, limitations, further research questions, references.
- `verify.py`: exact rational cost-profile calculator, greedy and exhaustive schedule comparisons, and signed integer reference contraction algorithms.
- `verification.txt`: actual output of the checker.
- `sources.md`: repository paths, source hashes, and targeted external literature screen.
- `Makefile`: reproducible build and check.
- `SHA256SUMS`: payload integrity hashes (does not hash itself).

Run `sha256sum -c SHA256SUMS` before rebuilding, `python3 verify.py` for finite checks, and `make pdf` for a PDF build. The checker requires Python 3.8+ standard library only. The PDF uses ordinary pdfLaTeX with AMS, Latin Modern, geometry, microtype, enumitem, booktabs, and hyperref. The verifier checks mathematical reductions and exact arithmetic identities; it deliberately uses ordinary matrix multiplication rather than the assumed fast multiplication circuits. No new Lean proof is provided, and no repository changes were made.
