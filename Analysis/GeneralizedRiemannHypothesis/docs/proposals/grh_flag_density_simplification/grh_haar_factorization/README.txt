A SHORTER FLAG-DENSITY ARGUMENT IN THE PROVEIT DIRICHLET GRH PROOF
================================================================

Start with report.pdf. Its complete editable source is report.tex.

RECOMMENDATION

Use the quotient by upper triangular matrices with real diagonal to replace
the current signature-dependent coordinate Jacobian. As a second stage,
derive the flag-density integrals from a common Haar-factorization/cutoff
theorem, and obtain the compact Levi factorization by uniqueness of positive QR.

The report proves the mathematical replacement with the source's exact Haar
normalization and gives a source-specific migration plan. It compares the
proposal with all 13 live proposal packages at the pinned revision and with
their historical exclusion inventories. The known compact Iwasawa observation
already present in the source is explicitly credited.

SOURCE SNAPSHOT

Repository: https://github.com/VladimirReshetnikov/ProveIt
Revision: 9728890ff07679e97537b5c8ff90a9c948f867b7
Mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679
Date: 2026-11-28
Target: Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/
        Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean

The source archive itself is not duplicated here. Pinned URLs, hashes and
the inventory in audit/source_snapshot.json identify every inspected source.
Any later bounded freshness check is recorded separately in audit/freshness_note.txt.

CONTENTS

report.tex / report.pdf
    Complete derivation, scope, source links and implementation recommendation.

audit/
    Reproducible source/proposal inventory, module hashes, external identifier
    uses, full nonduplication review and historical-exclusion provenance.

checks/
    Exact and seeded numerical diagnostic script, results and independent
    mathematical review. See checks/README.txt.

lean/INTEGRATION.txt
    Proposed interfaces, migration sequence and exact compatibility boundary.

lean/QUOTIENT_FIRST_PATCH.txt
    Detailed low-infrastructure first patch, including the pinned Mathlib
    determinant API and exact source linear-map identification.

lean/FixedFactors.lean
    Small abstract uniqueness lemma, supplied as illustrative Lean source.
    Contains no sorry or new axiom, but has NOT been compiled in this review.

NOTICE.txt / third_party/
    Upstream attribution and license information for the reproduced historical
    exclusion inventory and source references.

MANIFEST.sha256
    Integrity hashes for packaged deliverables (excluding the manifest itself).

REPRODUCE

From this directory:

    python3 checks/check_haar_factorization.py
    python3 audit/audit_sources.py --repo /path/to/ProveIt --out /tmp/grh-audit
    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    sha256sum -c MANIFEST.sha256

Python diagnostics require NumPy and SymPy. The source audit requires only
standard-library Python and Git and expects the exact pinned checkout.
The PDF builds with a standard TeX Live installation and ordinary LaTeX packages.
No bibliography download, external graphics, or network access is required.

VALIDATION STATUS

The mathematical replacement is proved in the report. Exact finite diagnostics
and seven numerical QR tests passed; their precise cases, versions, seed and
tolerances are recorded in checks/. The source audit regenerated deterministically.

No full Lean build of the GRH repository was run. The new measure-theory layer
has not been implemented or elaborated. No measured net line saving, runtime
improvement or independent certification of the RH/GRH proof is claimed.

The 452 physical lines in the report are disjoint gross replacement targets,
not net deletion counts. All new helpers must be counted before measuring savings.
