A DIRECT CONVOLUTION PROOF OF THE BESSEL SCHUR BOUND
Proof simplification review — November 28, 2026

START HERE

Read report.pdf, or edit and compile report.tex. The proposal replaces the
abstract orbit-space stage of the Bessel Schur bound by a scalar adjoint-energy
argument and an exact quotient norm identity. It preserves the current public
theorem, including its exact formal-degree coefficient and its L1-only test
function hypothesis.

The conceptual reduction is substantial within this one analytic step. The
conservative gross old material is 257 physical lines in a 672-line source
file. No net Lean deletion, whole-project reduction, or build-speed improvement
has been measured. This review does not independently certify the complete
RH/Dirichlet-GRH development.

REVISIONS

Repository: https://github.com/VladimirReshetnikov/ProveIt
Detailed source snapshot:
  f05a07be3bda29ddd100931fdb4bb28aeeaaa52b
Proposal and relevant-source refresh:
  8a46c237166c8473d6dfac37fe998cd14fe3ff5e

The exclusion audit covered all 22 proposal directories at the first revision,
including older mechanisms recorded within them. It then checked the two new
packages and every intervening proposal change at the refresh, where 15
directories remain. Retired proposals remain excluded. The target, its direct
consumer, and the relevant kernel definitions are byte-identical at the two
revisions.

CONTENTS

report.tex / report.pdf
  Complete mathematical proof, exact source contract, integration plan, source
  accounting, relationship to earlier proposals, and verification limits.

lean/SchurCore.lean
  Successfully checked abstract adjoint-cubic norm estimate and finite-factor
  ENNReal cancellation. No sorry or new axioms. The printed dependencies of
  both declarations are propext, Classical.choice, and Quot.sound.

lean/lean-toolchain / lean/lakefile.toml
  Lean 4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

integration/SchurIntegrationCandidate_UNCOMPILED.lean
  Source-aware candidates for the correlation wrapper and exact quotient norm
  transfer. Not compiled, not a complete replacement, and not part of the
  checked core. Read integration/STATUS.txt before using them.

code/check_schur_convolution.py
  Exact Gaussian-rational checks on noncommutative S3, with 32 trials, a
  nontrivial quotient, sharp equality, the zero case, and a counterexample to
  weakening the minimal-idempotent hypothesis to ordinary idempotence.

code/audit_schur_scope.py
  Reproducible lexical source audit. Verifies all 803 Lean file hashes against
  the bundled source manifest and checks declaration anchors before emitting
  counts, spans, consumers, and the import path. This is not a Lean dependency
  checker.

audit/
  Full proposal comparison, refreshed comparison, source and proposal
  manifests, source intervals, declaration inventory, and consumer records.

validation/
  Actual Lean compiler record, exact finite-group output, and PDF QA record.

third_party/
  Upstream license, notice, and attribution retained for the source-aware
  integration candidate. The upstream proof itself is not bundled.

MANIFEST.sha256
  SHA-256 checksums for the deliverable files, excluding the manifest itself.

REPRODUCE THE LEAN CORE

With elan/Lake available, from the lean directory:

  lake update
  lake exe cache get Mathlib/Analysis/InnerProductSpace/Basic.lean Mathlib/Basic/ENNReal/Basic.lean Mathlib/Tactic/Ring.lean
  lake env lean SchurCore.lean

The recorded verification used a checkout of Mathlib at the same pinned
revision and ran `lake env lean ../SchurCore.lean` from that checkout. The
source hash is recorded in validation/lean_core_verification.json. This checks
the abstract core only; it does not check the integration candidate or rebuild
ProveIt.

REPRODUCE THE EXACT FINITE CHECKS

From the archive root, with Python 3 and no external dependencies:

  python3 code/check_schur_convolution.py

Expected result: all exact rational checks passed. Finite-model checks test
orientation and normalization; the general proof is in report.pdf.

REPRODUCE THE SOURCE AUDIT

Prepare a ProveIt checkout at the detailed source revision above, then run:

  python3 code/audit_schur_scope.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src /path/to/audit-output

Use the baseline revision, not an arbitrary current branch: any source hash
change intentionally causes the audit to fail. Expected key results are 803
files, 474855 physical lines, 257 gross old target lines, eleven obsolete
helpers, zero external occurrences of those helpers, and one external use of
the preserved public endpoint. These are lexical facts, not compiled
dependency guarantees or measured net savings.

BUILD THE PDF

With a standard TeX Live installation providing the packages listed at the
start of report.tex:

  pdflatex -interaction=nonstopmode -halt-on-error report.tex
  pdflatex -interaction=nonstopmode -halt-on-error report.tex

The supplied PDF was compiled from this TeX source and rendered for visual
inspection. All bibliography links use immutable repository revisions.

VERIFY THE ARCHIVE CONTENTS

From the extracted archive root:

  sha256sum -c MANIFEST.sha256

IMPLEMENTATION ACCEPTANCE

Complete the scalar integral adapters, preserve the statement of
IsBoundedMeasurable.lintegral_sq_convolve_convolve_le, compile its actual
consumer, and then remove unused old helpers. A full project build and public
theorem axiom check are required before claiming an integrated simplification.
In particular retain the case z outside L2, the 0*infinity=0 convention, the
left-ideal condition e*x=x, and the exact d^-2 coefficient.
