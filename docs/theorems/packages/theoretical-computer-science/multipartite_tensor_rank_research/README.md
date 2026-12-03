# An exact mass law for multipartite graph tensors

Research note, 3 December 2026. Prepared for the ProveIt theorem collection.

## Main results

- **Exact rank law.** For complete multipartite support with edge logarithms equal to products of positive vertex masses across distinct parts, the exponent is `M²/4 - max(b-M/2,0)²`, where `M` is total mass and `b` is the largest part mass. A grouping into at most three blocks certifies the lower bound.
- **Exact flattening gap.** The maximum cut exponent is `M²/4 - δ²`, where `δ` is the optimal subset-sum discrepancy of the part masses. The sharp exponent ratio is 9/8, with equality precisely at three equal positive part masses. Deciding cut-tightness on binary-encoded masses is weakly NP-complete; computing the rank exponent is polynomial-time.
- **Uniform linear amortization.** On `r >= 3` parties, let `n = r-1`. The `r` distinct same-support graph tensors with mass `n` at one center and `1` elsewhere each have asymptotic rank `q^(n²)`. Their direct sum has rank at most `q^(n²) * sum_{h=0}^n q^(-h²/36)`. The amortization is Θ(r) uniformly at all integer alphabets `q >= 2`, and approaches the maximal factor r as q grows, uniformly in r.

## Files

- `paper.tex`: full LaTeX manuscript with proofs and bibliography.
- `paper.pdf`: compiled manuscript.
- `sources.md`: exact repository paths, provenance, and imported statements.
- `verify.py`: standard-library Python exact-rational and combinatorial checks.
- `verification.txt`: captured output of a successful test run.
- `Makefile`: commands for rebuilding PDF and repeating checks.
- `SHA256SUMS`: checksums of the above files.

## Reproduce

Run `python3 verify.py` to repeat finite tests. Run `make` with a standard TeX Live installation (pdfLaTeX, AMS packages, Latin Modern, microtype, hyperref) to rebuild the paper. `sha256sum -c SHA256SUMS` verifies the delivered files before rebuilding.

## Mathematical status

The proofs are conditional on the catalogued exact rectangular exponent and the external complete-graph tensor rank upper bound from H. Zhou, arXiv:2611.38525 (28 November 2026). The latter is stated as an additional assumption, not silently imported as a proved consequence of the catalog. The batch theorem needs only the complete-graph upper bound and standard spectral duality. The novelty screen is not exhaustive. The most distinctive candidate contribution is the many-center ordered-deficit estimate and the resulting uniform amortization theorem; no claim of resolving a previously named open problem is made. The tests do not constitute a formal verification. No repository changes were made.
