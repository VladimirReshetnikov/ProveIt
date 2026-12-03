# Two sharp thresholds for exact Ising sampling on trees

Research note dated 3 December 2026. Prepared in response to the ProveIt theorem-catalog research request.

## Main mathematical contributions

Let `b=d-1` for the infinite regular tree, and let `theta=tanh(beta)` be the free Ising edge correlation.

- **Exact finite-mean query threshold:** a genuine automorphism-equivariant exact sampler with finite expected number of distinct IID vertex labels inspected exists iff `theta < 1/b`. Below this threshold an explicit sampler has an exponential moment; at equality a terminating sampler exists but no sampler has finite mean query count.
- **Universal all-moment weighted covariance theorem:** for any bounded invariant field with an equivariant adaptive query implementation, and any `0 < p <= 1`, finite `E[N^p]` forces `sum_{k>=1} b^(p*k) |Cov(Y_o,Y_v)| < infinity` (where `dist(o,v)=k`). An explicit bound is proved. There is no restriction on how far queries can jump, nor on the entropy of each input label.
- **Fractional-moment barrier:** for `1/b <= theta <= 1/sqrt(b)`, every exact adaptive sampler has infinite `E[N^p]` for `p >= -log_b(theta)`, if a terminating sampler exists. At reconstruction criticality, even `E[sqrt(N)]` is infinite.
- **Approximation barrier:** at reconstruction criticality, invariant-coupling error epsilon requires `E[N] = Omega(epsilon^(-1/2))` and `E[sqrt(N)] = Omega(sqrt(log(1/epsilon)))`. This covers sparse adaptive queries, not just block factors.
- **Other broadcast chains:** a spectral obstruction for stationary reversible Markov chains and an exact finite-mean threshold for finite-state copy-or-resample chains, including the free Potts broadcast law.

The measurable-factor phase diagram additionally assumes OpenAI family 236, as instructed. The new query estimates and the finite-mean threshold do not need that assumption. The existence of a terminating code strictly between the uniqueness and reconstruction thresholds is not established; fractional-moment and approximation lower bounds are not asserted optimal. Counting input-label inspections is not the same as measuring actual running time or bit complexity.

## Files

- `paper.tex`: complete LaTeX manuscript, including full proofs, explicit constants, comparison with prior work, and bibliography.
- `paper.pdf`: compiled manuscript.
- `verify.py`: dependency-free exact finite regression checks for transcript resampling, geodesic sphere counts, and the size-conditioning inequality.
- `verification.txt`: output of the executed checks.
- `sources.md`: source provenance and research scope.
- `proof_audit.md`: proof obligations and limitations.
- `build.sh`: reproducible local build and verification commands.
- `SHA256SUMS`: checksums for the deliverable files.

## Reproduce

Requires Python 3 and a standard TeX Live installation with `pdflatex` and the packages in the preamble. No network access is needed.

```sh
sh build.sh
```

The finite checks are not a proof assistant formalization. The mathematical argument is in the manuscript. A targeted literature review was performed; global priority and peer review are not certified.
