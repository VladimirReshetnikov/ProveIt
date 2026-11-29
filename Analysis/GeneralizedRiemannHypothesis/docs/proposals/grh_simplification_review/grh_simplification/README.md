# Finite sampling and direct CM symbols

This archive contains a mathematical and source review of the ProveIt RH and
Dirichlet GRH development at commit:

`9f4baafefb9e7b63eddc520f55747daf0ed20623`

Start with **report.pdf**. Its editable source is **report.tex**, with the included
`sections/*.tex` files. The report is dated November 28, 2026 in the client's
America/Los_Angeles timezone; the pinned commit timestamp is November 29 UTC.

## Recommendations

1. **Finite Schur sampling for theta norm balls.** A finite reconstruction identity
   determines a compatible ultrametric norm up to scale. A maximal determinant
   minor gives an exact Gauss basis and finite-free balls at attained radii. For a
   smaller first port, reconstruction alone gives finite generation and identifies
   the strict ball; the Gauss-basis layer is optional.
2. **Direct finite-idele CM symbol.** Evaluate the splitting character on finite
   real-subfield ideles directly, using the existing sign-refined norm decomposition.
   This avoids the full-idele norm-kernel construction before its local -1 consumer.
3. **Secondary appendix.** Apply the existing scalar height moment to prefix-head
   weights. This is a reusable interface, not a stronger quantitative estimate.

## Scope and accounting

The mathematical replacements are proved in the report. The generic Lean kernels
are checked; their source-specific adapters have not been compiled into ProveIt.
No upstream source file was modified and no full GRH rebuild was performed.

No significant net shortening of the entire proof has been established. The theta
route simplifies the mathematics and strengthens an interface but may be initially
line-neutral. The CM route has 219 physical / 175 nonblank code lines of gross old
replacement surface, before subtracting the new formula and adapters. Gross target
spans are not net deletions.

The novelty comparison explicitly credits the previous finite elliptic theta
sampling and scalar height-moment proposals. It does not claim literature novelty
for Schur reconstruction, Cramer's rule, maximal-minor bases or class field theory.

## Contents

- `report.pdf`, `report.tex`, `sections/`: full report and all TeX sources.
- `lean/`: three checked Lean component files, pinned Lake configuration and toolchain.
- `checks/`: reproducible finite examples, source audits and component-check driver.
- `evidence/`: source hashes/counts, proposal inventory, successful Lean outputs,
  finite-check results and PDF verification.
- `notes/`: source integration blueprints, independent mathematical review and
  detailed novelty boundaries.
- `PROVENANCE.txt`, `LICENSE-ProveIt-Apache-2.0.txt`: attribution and upstream license
  for the adapted determinant/Cramer proof.
- `SHA256SUMS.txt`: hashes of the delivered archive contents, excluding this manifest.

## Reproduce the Lean checks

The recorded checks used Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, matching the pinned source manifest.
Eight printed main declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; their logs contain no `sorryAx`.

From `lean/`, with the appropriate Lean toolchain installed:

```sh
lake update
lake exe cache get
lake env lean FiniteFrameNorm.lean
lake env lean FiniteValuationAuerbach.lean
lake env lean PrefixHeightMoments.lean
```

Alternatively, use an existing checkout of that Mathlib revision:

```sh
python3 checks/check_lean.py --mathlib /path/to/mathlib --lake /path/to/lake
```

The component driver preserves compiler output and hashes in `evidence/`.
Neither route imports or checks the full GRH project.

## Reproduce examples and source audits

```sh
python3 checks/check_finite_sampling.py
python3 checks/audit_cft.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src --output evidence/cft_source_audit.json
python3 checks/audit_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src --output evidence/source_metrics.json
```

The source audit requires the pinned ProveIt commit. Its imports and references are
textual; successful audits do not substitute for a downstream build after deletion.

## Rebuild the PDF

Run twice from this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error report.tex
```

The delivered PDF was rendered to page images and visually inspected. TeX auxiliary
files and upstream source trees are intentionally omitted from this archive.
