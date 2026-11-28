# Two further simplifications of the ProveIt GRH development

Read **report.pdf** first. The complete LaTeX source is **report.tex** plus **sections/**.

## Main recommendation

Use one explicitly normalized finite-Hecke operator interface to replace three local constructions:

1. Spherical visibility follows from a denominator-free symmetrizer reconstruction identity, proved by an elementary parabolic recurrence.
2. The spherical eigenform is the direct average of the original Iwahori eigenform; a short minuscule Satake calculation gives all its Hecke eigenvalues.
3. A finite-Hecke identity for the operator times its adjoint supplies every recurrence in the existing root-chain lemma. This makes the partial-hyperplane and dual-lattice counting layer unnecessary after its two consumers are converted.

An independent second proposal constructs glued lattices from one exact integral projector lifting a residue-space splitting, followed by an explicit square-zero congruence gauge.

The report identifies **1,027 gross source lines** in the joint Hecke review region and **289** in the gluing region. These are regions for replacement before accounting for new adapter code, **not measured net savings**.

## Scope and verification

Repository: VladimirReshetnikov/ProveIt

Snapshot: `2e2be247561b157e0c6fe9d2ac061a444865c54b`

The supplied development concerns RH and GRH for Dirichlet L-functions. This is a mathematical simplification review, not an independent end-to-end certification of the claimed RH/GRH proof. No new Lean port, full project build, or kernel replay is claimed.

The replacement identities have paper proofs, independent mathematical reviews, and exact finite checks. Repeated roots, resonances, characteristic two, varying residual ranks, rank-one normalization, and the original pro-p-Iwahori testing domain are addressed explicitly.

The exclusion audit covers 14 current proposal bundles (57 main prose files), 28 historical mechanisms recorded in them, and four close historical reports inspected directly. The proposed Hecke and residue-projector mechanisms are additional to that inspected corpus; this is not a claim of priority for classical Hecke algebra or elementary projector algebra.

## Reproduce the computations

Python 3, standard library only:

```sh
python3 checks/run_checks.py
```

The results are written to `results/`. These checks are finite algebraic consistency tests, not Lean kernel checks or a replacement for the all-rank proofs.

Build the PDF with a standard TeX installation:

```sh
python3 build_report.py
```

Regenerate the source manifest from an optional local checkout at the exact snapshot:

```sh
python3 checks/audit_sources.py /path/to/ProveIt > audit/source_manifest.json
```

## Contents

- `report.pdf`, `report.tex`, `sections/`: complete analysis, proofs, normalization adapter, source plan, exclusions, and verification limits.
- `checks/`: four standalone exact checkers, their runner, and the source-audit script.
- `results/`: saved successful JSON outputs and a check summary.
- `audit/`: source identities and declaration map, proposal manifest, detailed exclusion audit, historical source provenance, partial-Hecke consumer census, and change-scope table.
- `SHA256SUMS.txt`: hashes of the packaged deliverables.

## Attribution

The analysis refers to the ProveIt readable development and guide. Its README attributes the underlying proof to Levent Alpöge with Claude and identifies the upstream formalization. The referenced source package is Apache-2.0 licensed; its source tree is not redistributed in this archive. All repository links in the report are pinned to the reviewed revision, except the explicitly identified historical comparison reports.
