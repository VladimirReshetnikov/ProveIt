# Spectrahedral universality in Euclidean Ramsey theory

Research note, 2 December 2026. A solution to the spectrahedral-universality question in ProveIt's `ramsey_metric_universality` package, conditional on the catalogued OpenAI Math family 172 tensor classification.

## Results

* Every nonzero pointed rational or real-algebraic spectrahedral cone is linearly isomorphic to the closure of a finite Euclidean Ramsey configuration's positive-definite metric cone. Relative interiors correspond exactly to positive-definite metrics.
* For a strictly feasible rational section of the k-by-k PSD cone, the realizing set can consist of at most 64 k^4 rational points on the ordinary unit sphere in dimension 4 k^2, with a rational linear isomorphism. This geometric realization is unconditional; its Ramsey interpretation is conditional on the supplied premise.
* A maximum-rank algebraic facial reduction handles non-strictly-feasible presentations. Every nonempty compact rational or algebraic spectrahedron occurs as a normalized section.

## Contents

- `paper.tex` / `paper.pdf`: full mathematical argument, source references, qualifications, and further research questions.
- `realize.py`: standard-library exact rational frame compiler, including rational unit-sphere normalization when given a strictly feasible metric.
- `verify.py` / `verification.txt`: six exact finite rank certificates, Gram identities, and a normalization test. These complement the written proofs; they are not a machine-checked general proof.
- `example_elliptope.json` / `normalized_elliptope.json`: input and exact rational output for a nonpolyhedral 3-by-3 elliptope cone (4,098 distinct unit-sphere points in dimension 36). The output also stores the normalization factor T, so the metric embedding is explicitly M -> T^{-T} diag(M,...,M) T^{-1}.
- `SOURCES.md`: provenance and novelty limitations.
- `Makefile` and `SHA256SUMS`: reproduction and integrity.

## Reproduce

Python 3.9+ with no third-party packages, and standard TeX Live with pdfLaTeX, Latin Modern, amsmath, amssymb, amsthm, mathtools, booktabs, microtype, geometry, xcolor, hyperref, fancyhdr.

```sh
sha256sum -c SHA256SUMS  # before modifying delivered files
python3 verify.py
python3 realize.py example_elliptope.json --normalize -o reproduced.json
cmp normalized_elliptope.json reproduced.json
make paper.pdf
```

The JSON input consists of `k`, a list `constraints` of rational symmetric matrices A with tr(AM)=0, and optionally `metric`, a rational positive-definite M satisfying every equation. Entries may be integers or fraction strings. `--normalize` validates the supplied metric and scales its trace to 1/2. Without it, the program outputs the unnormalized configuration. The code does not solve general SDP feasibility or implement the algebraic facial reduction. The four-square routine is exact but may require large time and memory for large input denominators; no polynomial bit-complexity claim is made. All point-count bounds refer to independent constraints (redundant constraints can be removed in advance).

## Status

This is a candidate new research result with a complete written proof under the requested assumption, not a claim of verified publication priority. No new Lean formalization or independent peer review was performed. The repository was read only. The theorem concerns the closure of the positive-definite metric cone, not all singular real-metric projections.
