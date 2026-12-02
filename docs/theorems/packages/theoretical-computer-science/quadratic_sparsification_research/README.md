# Deterministic subexponential approximation and certified energy histograms for dense quadratic Boolean systems

Research note, 1 December 2026. Start with `paper.pdf` (12 pages); `paper.tex` is the complete LaTeX source.

## Main results

- Conditional on the rank-sensitive counting result already in ProveIt, dense signed quadratic Boolean optimization and an exact bivariate histogram of a uniformly accurate surrogate can be computed in bit time `poly(L, 1/eps) * 2^O(rho(n/eps^2 + m + 1))`, with `rho(t)=t/sqrt(log_2(2+t))`, `m` the number of fixed-width hard CNF clauses and `L` the input bit length. The feasible optimizer has absolute loss at most `eps * W`, where `W` is twice the sum of the absolute nonconstant quadratic/spin-field coefficients. The histogram has pointwise score error at most `eps * W/2` on every original assignment.
- An independent polynomial-space theorem, using OpenAI's fixed-width #CNF result, has exponent `O(U loglog(4+U)/sqrt(log(2+U)))`, where `U=1+n/eps^2*(1+log(1/eps))`. This remains subexponential with vanishing logarithmic error even for arbitrarily dense fixed-width hard CNFs.
- The histogram gives simultaneous all-cardinality optimum estimates, shifted exact tail-count certificates, quantile and log-partition bounds, and exact surrogate-conditioned sampling. Unrestricted weighted Boolean Max-2-CSP, Max-Cut and Max-Bisection obtain relative approximation guarantees under the stated normalizations.
- An unconditional support-size lower bound for uniform additive cut approximation on the complete graph matches the upper order: `Theta(min(n/eps^2, n^2))` for nonnegative reweighted edge coresets. This is not a lower bound on every optimization algorithm.

## Archive contents

| File | Purpose |
| --- | --- |
| `paper.tex`, `paper.pdf` | Theorem statements, full proofs, rational spectral barrier construction, bit-complexity audit, related work and further questions |
| `verify.py` | Python standard-library exact finite reference checks |
| `verification.txt` | Output from running the reference checks |
| `sources.md` | Source paths and dependency/novelty audit |
| `build.sh` | Rebuild and rerun checks |
| `SHA256SUMS` | Checksums of original archived files |

Reproduce with `python3 verify.py` and `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` (run three times or use latexmk). `sha256sum -c SHA256SUMS` checks the original files before rebuilding. The reference tests use small examples and exhaustive evaluation, not the imported fast solver. The rational BSS code is a finite exact reference, with brute-force small-instance rank selection; the proof describes a polynomial-bit rank-selection implementation. No practical crossover benchmark is claimed.

## Scope and status

The upstream #CNF and rank-sensitive contraction theorems are taken as correct per the request, not independently re-proved or machine-checked. The new reductions and coreset lower bound are proved in human-readable form, not Lean. The general conditional fixed-error Max-Cut sparsification transfer is earlier work and receives explicit credit. The candidate contribution is the stronger joint quantitative, signed/rational, dense-hard-constraint, histogram and support-barrier package. Worldwide priority or breakthrough status is not certified. This is a research manuscript, not a peer-reviewed publication. No repository files were modified.
