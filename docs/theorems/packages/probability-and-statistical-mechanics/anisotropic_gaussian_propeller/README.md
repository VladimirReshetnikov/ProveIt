# The anisotropic Gaussian propeller

Research note prepared 2026-12-02, in response to a request to derive significant new results from ProveIt's theorem collection, including `docs/theorems/web`.

## Deliverables

- `anisotropic_propeller.tex` and `anisotropic_propeller.pdf`: complete theorem statements and proofs, equality classification, scope and further questions.
- `phase_diagram.pdf`: vector figure included by the TeX source.
- `verify.py`: exact symbolic identities and deterministic-seed numerical sanity checks; regenerates the phase diagram and CSV.
- `verification.txt`, `critical_noise_checks.csv`: actual run output. The CSV reports truncated Hermite-series comparisons and the analytic truncation bound (not a rounding-error enclosure).
- `SOURCES.md`: repository provenance, exact external theorem interfaces and priority limitations.
- `Makefile`: reproducible build commands.
- `SHA256SUMS`: file integrity hashes.

## Main contributions

1. A sharp two/three-cell phase transition at the eigenvalue ratio 2/3 for a positive semidefinite weight of rank at most two, with complete equality classification and no restriction on cell masses.
2. The exact feasible region of projected two-dimensional Gaussian first-moment covariance eigenvalues; every admissible point is constructively realized by a deterministic partition.
3. Higher-rank spectral upper and lower bounds from the assumed all-dimensional isotropic propeller theorem.
4. The exact first two high-noise coefficients for centered label agreement in rank at most two, for fixed finite label count.
5. A cubic finite-noise advantage over the optimal binary rule at critical anisotropy, and a sufficient instability band extending linearly into the subcritical regime.

## Reproduction

The supplied PDF was compiled with pdfLaTeX. The Python script requires Python 3, NumPy, SciPy, SymPy and Matplotlib. From the extracted archive directory:

```sh
make verify  # regenerates verification.txt, critical_noise_checks.csv, phase_diagram.pdf
make paper   # compiles the paper twice to resolve cross-references
```

The mathematical rank-two proofs are self-contained apart from standard Gaussian integration, Hermite expansions and elementary compactness. The higher-rank bound assumes the catalogued Gaussian propeller theorem as requested. The comparison against all two-cell noisy rules uses classical Borell Gaussian noise stability. The computational checks do not certify the proofs, and no Lean formalization is claimed. The exact finite-noise transition and the unrestricted higher-rank weighted optimization remain open in this note. The results are candidates for novelty; no exhaustive priority search or independent referee review was performed.
