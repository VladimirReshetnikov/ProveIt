# A finite Taylor expansion suffices at the remote cutoff

This package proposes one additional simplification of the theta-lift proof of
Dirichlet GRH in VladimirReshetnikov/ProveIt. It assumes the existing adaptive
far-cutoff proposal and credits the historical real-sample proposal for positive
finite-difference kernels. Neither of those proposals is presented as new.

## The recommendation

Permit the remote logarithmic cutoff to range in `[A,A^2]`, where
`A=x^(epsilon/12)`. Use the fixed-order positive density

`p_(N,t)(v)=N t exp(-t v) (1-exp(-t v))^(N-1)`, with `t=A^(-3/2)`.

Its average is a finite difference of ordinary real Laplace samples. A finite
Taylor approximation at zero of order `N-1` makes that average small. Elementary
tails and interval positivity select the required signed favorable cutoff.
Choosing fixed `N>14+48/epsilon` gives the `x^(-2)` error needed by the existing
arithmetic endpoint, uniformly for the frozen place ratio `0<=c<=A^6`.

The additional simplification is the finite-Taylor localization theorem and its
arithmetic integration. It removes the adaptive selector's growing-order
Gamma/Cauchy obligations. The current final one-sided remainder coefficient
`544*phi(Q)+3` is preserved.

## Start here

- `report.pdf`: complete mathematical argument and source integration plan.
- `report.tex`: editable source, including pinned primary references.
- `notes/mathematical_details.md`: detailed calculation and arithmetic adapter.
- `notes/independent_review.md`: independent review of signs, quantifiers,
  constants, the real Laplace formula, and all scale conditions.
- `notes/nonduplication_review.md`: comparison with the closest current and
  historical proposals.
- `notes/final_freshness.md`: bounded final comparison through commit
  `ca29a241d168a0d21097271e0d0fcf95d6d877d1`; the complete union has 46 proposal folders.
- `notes/proposal_history_review.md`: historical exclusions and reasons two
  initially considered approaches were withdrawn.
- `artifacts/proposal_exclusions.tsv`: directory-by-directory overlap inventory.
- `artifacts/*manifest.json`: reviewed source/proposal inventories.
- `artifacts/source_audit.json`: comment-aware Lean source metrics, imports,
  and declaration-name references at the pinned initial snapshot.
- `artifacts/source_contract_comparison.json`: immutable blob comparison of
  eleven source interfaces between the initial, intermediate, and final inspected snapshots.
- `scripts/`: executable checks described below.
- `SHA256SUMS`: checksums of the complete package contents except this checksum file.

In the exclusion table, `latest_observed_touch_commit` is the last recorded change
to that folder and does not by itself assert that the proposal was retired.
Retirement decisions are documented separately.

The report is authoritative where a supporting note uses alternative indexing
for the kernel or a sharper pre-existing floor bound. The final report uses the
same index `N` throughout, and proves a sufficient elementary floor bound.

## Status and limits

This is a mathematical replacement proposal, with complete proofs in the report
and two independently written check suites. It is not a compiled Lean patch.
No full-project kernel replay, declaration-level dependency audit, measured net
Lean line reduction, or checker-time saving is claimed. The reviewed source is
unchanged. The exact formalization and integration gates are listed in the report.

The new selector needs real positive Laplace samples; other consumers may still
need the existing complex transform. Auxiliary prime windows retain their
separate quantitative input. The current Tauberian file's removal is already
targeted by previous proposals and is not counted again as an incremental saving.

## Reproduce the mathematical checks

Run from this extracted directory using Python 3.10 or later:

```sh
python3 scripts/check_finite_jet_selection.py
python3 -m pip install -r requirements.txt
python3 scripts/verify_binomial_cutoff.py
```

The first script uses only the standard library and passed 2,043 counted checks.
The second uses SymPy and mpmath and passed 872 counted checks. Results are written
to `artifacts/finite_jet_checks.json` and `artifacts/binomial_cutoff_results.json`.
The checks include exact polynomial cancellation, normalization, exponential and
oscillatory examples, weighted tails, rounding, endpoint exponents, and negative
controls. Numerical comparisons use exact arithmetic or high precision; the
second suite scales out tiny tail bounds before making relative comparisons.

These 2,915 checks exercise formulas and boundary cases. They do not prove the
general theorem or replace the mathematical argument or Lean verification.

## Reproduce the source audit

The initial source audit requires a clean checkout at exactly
`76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf`. The comparison script additionally
requires commits `e091e5131af582af7dcc6f0ed4c9367f0569c6cc` and
`ca29a241d168a0d21097271e0d0fcf95d6d877d1` in the local object store.

```sh
python3 scripts/audit_sources.py /path/to/ProveIt --output artifacts/source_audit.json
python3 scripts/compare_source_contracts.py /path/to/ProveIt
```

The audit deliberately distinguishes module-import closure from elaborated
declaration dependencies. It parses nested Lean comments for lexical metrics;
it is not a security audit or a Lean parser. Source snapshots and the historical
proposal corpus are identified by immutable commit IDs in the report and
manifests. Relative file locations are preserved in those inventories.

## Build the PDF

With a normally configured TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error report.tex
pdflatex -interaction=nonstopmode -halt-on-error report.tex
```

Alternatively, a configured Tectonic installation can compile `report.tex`.
The report uses standard LaTeX packages and Latin Modern fonts. No images or
external bibliography database are required. Run twice so references and the
table of contents are resolved.

## Attribution

All statements about ProveIt and its proposals are supported by primary-source
links in the report. The signed selection architecture belongs to the prior
adaptive far-cutoff proposal; the positive finite-difference identity belongs
to the historical real-sample/nearest-poles proposal. This package claims a new
application and sufficient contract relative to the inspected proposal corpus,
not historical priority for binomial kernels, finite differences, or Laplace
averaging in mathematics generally.
