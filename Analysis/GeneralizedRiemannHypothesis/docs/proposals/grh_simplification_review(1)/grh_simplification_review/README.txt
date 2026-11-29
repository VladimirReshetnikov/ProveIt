A DIRECT ROUTE THROUGH THE RALLIS STEP
Review prepared for Vladimir Reshetnikov — 28 November 2026

START HERE

Read report.pdf, or rebuild it from report.tex. The principal recommendation
is to port the compact companion's exact finite-place cutoff into the readable
development, derive scalar norm sums directly, and compare the two actual Gram
forms through their common finite-dimensional Hecke image. This removes the
need for the universal bounded-function Rallis-series construction on this
proof path. The mathematical cutoff argument is already in the companion;
this review recommends and specifies its migration, and claims no priority
for that argument.

The report distinguishes an established alternative argument from an
implemented port. The complete readable port and the entire RH/Dirichlet-GRH
development were NOT built here. Three independent algebraic Lean artifacts
were compiled, with their exact scope and output recorded below.

CONTENTS

report.tex / report.pdf
    Main mathematical review, source links, novelty comparisons, migration
    plan, conservative size accounting, and supplementary investigations.

artifacts/
    CommonImageLimit.lean — a convergent series in a finite-dimensional image
      has an algebraic preimage; two weighted image series of one domain
      family have ONE common preimage, without a topology on the domain.
    SelfAdjointReduction.lean — reduction from a star-closed complex subspace
      to its self-adjoint part, including matrix commutants.
    AugmentationFactor.lean — the exact kernel/augmentation criterion for a
      functional equal to one on every member of a given vector family.
    Matching .check.log and .verification.md files record the successful
      compiler runs, source hashes, and precise limitations of each check.
    all_lean_checks.log records a subsequent check of all three delivered
      files together.
    example_checks.json records exact finite rational-arithmetic examples.

audit/
    source_manifest.json — SHA-256 and sizes of all 808 readable Lean files,
      with the Main import closure; source_verification.json records replay.
    source_locations.tsv — key declarations and immutable GitHub links.
    rallis_source_manifest.json — both source pins, selected file hashes,
      module budget, and the explicitly limited lexical-consumer audit.
    rallis_module_budget.tsv / rallis_regions.tsv — exact 2,030 / 1,212 / 818
      accounting and 157 wrapper lines. These are gross regions, not net
      savings after replacement code or implementation of earlier proposals.
    rallis_external_consumers.tsv / rallis_direct_imports.tsv /
      rallis_name_collisions.tsv — consumer evidence and namespace caveats.
    proposal_manifest.json / current_novelty_matrix.tsv /
      inherited_exclusions.tsv / historical_primary_manifest.json /
      proposal_audit.md / rallis_cutoff_novelty_review.md — novelty evidence,
      including the distinction between primary and inherited historical
      reading. No claim of a fresh full audit of every historical report.

notes/
    exact_cutoff_rallis_bypass.md — detailed source-backed main argument.
    rallis_port_contracts.md — five precise port boundaries and API mapping.
    rallis_localization_analytic.md — integrability, rapidness, and common
      image details checked independently.
    line_trace_selfadjoint.md — smaller complete conceptual trace reduction.
    woods_hole_degree_review.md — conditional geometric research direction;
      the necessary point-transfer normalization remains unproved.
    Remaining notes document rejected or conditional shortcuts, especially
      integral Schur lattices and the quantitative parameter hierarchy.

scripts/
    check_examples.py — standard-library exact finite checks.
    audit_sources.py — pinned readable source inventory and hash verification.
    audit_rallis_bypass.py — reproduce the Rallis source/consumer audit.
    verify_lean.sh — check all three isolated Lean artifacts in pinned Mathlib.

PROVENANCE

Readable repository:
  https://github.com/VladimirReshetnikov/ProveIt
  commit cb598e155abe988e665222b7865f30f2c10bebef
  Analysis/GeneralizedRiemannHypothesis/Lean/grh

Compact companion, referenced by the readable package:
  https://github.com/lsernau/grh-lean
  commit 72fead102f663d5c7a407964a13dc0cf9d977207
  grh-compact

Lean 4.35.0:
  compiler commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc
Mathlib:
  https://github.com/leanprover-community/mathlib4
  commit 56a005855ea17e0b0958f73ec801ae140b0a1679

The upstream README and NOTICE attribute the underlying proof to Levent
Alpöge with Claude and the compact rewriting to Anthropic. This archive is a
technical review, not an upstream distribution, endorsement, or independent
certification of the complete proof. Consult the upstream repositories for
their sources, notices, and Apache 2.0 licensing.

REPRODUCING THE CHECKS

1. PDF, with a normal TeX Live installation including the packages named at
   the start of report.tex:

       make

   The Makefile runs pdflatex twice for the contents and cross-references.

2. Exact finite examples (Python 3; no third-party libraries):

       python3 scripts/check_examples.py

3. Isolated Lean checks. In a Mathlib checkout at the pinned commit, install
   the toolchain from its lean-toolchain and fetch the required compiled
   dependencies, then run from this directory:

       bash scripts/verify_lean.sh /absolute/path/to/mathlib4

   The script checks the Mathlib commit before running all three files. Each
   theorem's printed axiom dependencies are propext, Classical.choice, and
   Quot.sound. These checks do not include the analytic cutoff or its port.

4. Readable source hashes and import inventory, with ProveIt checked out at
   the stated commit:

       python3 scripts/audit_sources.py /absolute/path/to/ProveIt \
         --verify audit/source_manifest.json

5. Reproduce the Rallis audit, with both repositories at the stated commits:

       python3 scripts/audit_rallis_bypass.py \
         /absolute/path/to/ProveIt /absolute/path/to/grh-lean /tmp/rallis-audit

   Compare the generated TSV and JSON files with audit/. This is a lexical
   audit with reviewed namespace collisions, not an elaborated dependency
   certificate.

6. Verify the delivered archive's file hashes from this directory:

       sha256sum -c SHA256SUMS.txt

IMPLEMENTATION ACCEPTANCE

Retain the exact public theta-lift and norm statements and all scalar
normalizations. Migrate all four client families before deleting the old
series layer. Build the full terminal Main target and run the repository's
endpoint axiom checks. Only a completed port on top of the assumed earlier
proposals can establish a net line saving.
