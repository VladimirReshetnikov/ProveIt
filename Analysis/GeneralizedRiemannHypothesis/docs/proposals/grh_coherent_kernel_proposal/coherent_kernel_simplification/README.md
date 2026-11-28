# One Gaussian formula for the real Weil representation

This archive proposes an additional simplification of the ProveIt RH / Dirichlet-GRH development. Read `report.pdf` for the complete mathematical argument and implementation plan; `report.tex` is its editable source.

## Recommendation

Compute the existing real Weil action on an exponential generating vector once. Extract its polynomial action, infinitesimal action and harmonic matrix coefficients from that formula. In the first Lean port, retain the existing theorem proving norm-level differentiability and identify the derivative by continuous point evaluation.

The first-port source regions contain **478 physical lines, 336 nonblank code lines and 17 declarations**. These are **gross replacement regions**, not a measured net saving. New kernel, scalar Gaussian-moment and interface proofs have to be charged against them.

## Status

- A complete paper-level derivation is included, in the repository's exact conventions.
- Reproducible exact algebraic checks and a separate floating-point check of the original integral passed; results are in `checks/verification.json`.
- The source and proposal corpus were inspected at pinned revisions.
- No Lean patch was integrated or compiled. No independent full-project kernel replay, new RH/GRH proof certification, or measured net line reduction is claimed.
- The existing Fejér density proposal and other mechanisms in the exclusion table remain excluded from this contribution.

## Provenance

Repository: https://github.com/VladimirReshetnikov/ProveIt

Baseline: `9728890ff07679e97537b5c8ff90a9c948f867b7`.

Intermediate freshness check: `11c18117e4851f82a2d3c8475994d61c2491f96f`. The proposal-directory diff only removes `bessel_dual_completion`.

Final freshness check: `9e26daab18c61da7fd9c994d667c4195d574f2c2`. It additionally removes the Green-socle, Green-character and `proof_simplifications` packages and adds `grh_quadric_density`. The new report and README were read in full: it concerns finite-place Hermitian norm densities, rather than the real oscillator action. Its mechanism is now excluded too. All removed mechanisms remain excluded.

The two selected Fock source files are unchanged across all snapshots. The current directory counts are 13, 12 and 10 respectively; the current/historical union in `audit/exclusions.csv` has 50 rows. Historical review depths are explicitly distinguished.

The kernel mathematics is classical. The proposed contribution is a specific common replacement interface for this Lean development. The report cites Davidson's 1987 primary paper and derives all conventions explicitly from the repository.

## Files

| File | Purpose |
|---|---|
| `report.pdf`, `report.tex` | Full argument, proof architecture, source accounting, exclusions, validation and limits |
| `lean_blueprint.md` | Exact intended interfaces and port order; pseudocode is not typechecked |
| `checks/verify_kernel.py` | Exact algebraic tests, Wick-moment comparison, harmonic and generator checks, numerical original-integral check |
| `checks/verification.json` | Recorded results and software versions |
| `checks/audit_source.py` | Reproducible pinned-source census and lexical references |
| `audit/source_regions.json` | Source hashes, first-port and full-region counts, consumer references |
| `audit/novelty.md` | Detailed comparison with the nearest existing proposals |
| `audit/exclusions.csv` | All current and historically inventoried mechanisms, with review depths |
| `audit/freshness.json` | Later-revision comparison |
| `audit/independent_review.md` | Independent mathematical and source-convention audit, plus remediation of review comments |
| `MANIFEST.sha256` | Integrity hashes for the files in this archive |

## Reproduce the checks

Run from the extracted directory with Python 3, SymPy and NumPy:

```bash
python3 checks/verify_kernel.py --output checks/verification.json
```

The recorded run used Python 3.12.14, SymPy 1.14.0 and NumPy 2.3.5. Exact checks include 35 block identities, 130 polynomial Gaussian-moment comparisons, 986 harmonic coefficients and 1120 ordered-generator cases. The last group differentiates the actual rational block-kernel expression along complexified matrix-unit curves; it does not assert that those individual curves lie in U(p,q).

For the source audit, supply a clone containing the baseline Git commit:

```bash
python3 checks/audit_source.py --repo /path/to/ProveIt --output audit/source_regions.json
```

The audit reads Git objects at the baseline even if the working tree is at another revision. It scans 803 Lean files. The comment-stripped token scan is not Lean environment dependency analysis.

## Build the PDF

With Tectonic:

```bash
tectonic report.tex
```

Or with a configured TeX Live / pdfLaTeX installation:

```bash
pdflatex -interaction=nonstopmode -halt-on-error report.tex
pdflatex -interaction=nonstopmode -halt-on-error report.tex
```

The report uses standard LaTeX packages and no external images or fonts. The delivered PDF was compiled with pdfLaTeX and visually checked after rendering.

## Upstream material

The archive does not contain a copied or modified upstream proof tree. Source citations and hashes identify the original material. The scripts are supporting diagnostics, not substitutes for the mathematical proof or a Lean kernel check.
