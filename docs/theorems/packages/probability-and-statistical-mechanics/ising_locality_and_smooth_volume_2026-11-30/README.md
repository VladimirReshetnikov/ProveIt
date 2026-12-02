# Locality at the Ising threshold and exact volume near a ball

Prepared for Vladimir Reshetnikov on November 30, 2026.

This archive contains two complete human-readable mathematical manuscripts,
their LaTeX sources and PDFs, exact finite checks, numerical illustrations,
source pins, and a separate internal proof-review report.

## Start here

- `critical_ising_locality.pdf` / `.tex`: an explicit inverse-radius obstruction
  to local simulation of the free Ising state on a regular tree at the
  reconstruction threshold. Any exact finitary IID coding has infinite expected
  coding radius. The paper also proves quantitative invariant-coupling bounds,
  a finite-covariance-range extension, near-threshold logarithmic divergence,
  and a Gaussian comparison showing the covariance-level exponent is optimal.
- `smooth_volume_complexity.pdf` / `.tex`: an explicit encoding of the permanent
  as the volume of real-analytic, centrally symmetric, positively curved bodies
  in dimension n+1, within any prescribed finite-order smooth neighborhood of
  the unit sphere. The volume/permanent identity has no error term.

## What is proved and what is assumed

The first paper's quantitative obstruction is proved from the Ising covariance
and classical tree spectral theory. The accepted OpenAI family 236 theorem
supplies existence of an IID factor at the reconstruction threshold; it makes
the result an existence-versus-locality separation. This package does not prove
that a *finitary* representation exists at that threshold.

The second paper's construction, volume formula, convexity, curvature estimates,
and one-query #P-hardness reduction are proved directly. Its superpolynomial
arithmetic and formal-border circuit bounds use the permanent lower bounds in
`anthropics/formal-math`, accepted as requested. The arithmetic circuit model
uses addition and multiplication with arbitrary real constants. It is not a
claim about every conceivable computational model or about fixed-error
numerical approximation.

All three repositories in the research request were surveyed. The AxiomMath
repository supplies no theorem used in the final proofs. Exact source commits,
statement blobs, and dependency boundaries are recorded in `sources/`.

These are proposed research contributions with complete written proofs. A
targeted comparison with primary literature found no exact prior match to the
quantitative statements/constructions, but historical novelty and worldwide
breakthrough status have not been established. The separate reviews in this
archive are internal AI proof-review passes, not external peer review.

No file in this package claims a completed Lean formalization. The upstream
Lean projects were inspected for statements and dependencies but were not built.

## Reproduce the checks and PDFs

Use Python 3 with `sympy`, `numpy`, `scipy`, and `matplotlib`. A standard TeX Live
installation with pdfLaTeX and the packages named in the manuscripts suffices.

```bash
python3 code/verify_ising.py
python3 code/verify_volume.py
python3 code/rebuild.py
```

`rebuild.py` compiles both manuscripts twice and checks for unresolved references
and overflowing boxes. If a local TeX installation has no prebuilt pdfLaTeX
format, it generates a private one under `.build/`; it does not require network
access when the TeX source packages and fonts are installed.

The Ising check independently enumerates pairs of vertices on finite tree
spheres using exact rational arithmetic, checks the Chebyshev recurrences and
quadratic constant symbolically, and uses numerical quadrature only to illustrate
the Gaussian asymptotic. Its figure distinguishes proved bounds from numerical
illustrations. The volume check expands the real polynomial and integrates its
monomials independently, then checks sample Hessians by exact rational LDL
decomposition. These finite computations supplement the proofs; they do not
replace an all-dimensional proof or formal verification.

## File guide

| Path | Purpose |
| --- | --- |
| `code/verify_ising.py` | Exact finite sphere/polynomial checks and Gaussian illustration |
| `code/verify_volume.py` | Independent exact integration, symmetry, and Hessian checks |
| `code/rebuild.py` | Portable two-pass PDF build |
| `verification/ising_verification.json` | Ising verification results |
| `verification/volume_checks.json` | Volume verification results |
| `verification/gaussian_truncation.csv` | Numerical Gaussian approximation data |
| `verification/build_report.json` | Final compilation status and PDF page counts |
| `verification/pdf_visual_review.json` | Visual review of all 22 PDF pages |
| `figures/ising_locality_bounds.pdf` / `.png` | Plot included in the Ising manuscript |
| `sources/provenance.json` | All repository pins and theorem dependency boundaries |
| `sources/volume_source_metadata.json` | Exact Anthropic statement metadata |
| `sources/volume_literature_log.json` | Volume literature comparison |
| `review_notes.txt` | Separate internal mathematical review |
| `SHA256SUMS` | Integrity hashes for the distributed files |

The papers contain their own bibliographies and exact theorem statements.
