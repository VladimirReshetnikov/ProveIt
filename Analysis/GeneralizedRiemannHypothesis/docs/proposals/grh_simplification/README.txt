GRH SIMPLIFICATION: CHARACTERISTIC-POLYNOMIAL FILTERS
==================================================

Reference repository: https://github.com/VladimirReshetnikov/ProveIt
Reference commit: a4a5474ef487d8c8e0bcb317ca10bdb3161f9ef3
Date: 28 November 2026

START HERE
----------
grh_simplification_report.pdf is the complete report.
grh_simplification_report.tex is its self-contained LaTeX source.

The main contribution is a direct mathematical proof of the existing twisted
eigensystem transfer theorem using normalized characteristic-polynomial
cofactors. It avoids the auxiliary representation in End(V) x End(W).
The same lemma gives the eigenfunctional and finite-word certificate results.
An optional positive-Hermitian-form argument simplifies the last identified
strong generalized-eigenspace consumer in this spectral layer.
An independent appendix-level proposal replaces a uniform L-function
three-lines estimate by direct Abel summation.

STATUS
------
The report supplies complete mathematical proofs and a source/proposal audit.
It is not a compiled Lean patch or a fresh validation of the entire RH/GRH
development. The source footprint figures are review regions, not net
deletions. No build-time improvement is claimed.

The reviewed public GRH statements are for Dirichlet L-functions.
Novelty is relative to the 17 current proposal folders and the historical
directions discussed in them, not a claim that polynomial filters or Abel
summation are new mathematical techniques.

CONTENTS
--------
evidence/
  baseline.json
  source_manifest.json
  primary_filter_source_map.json
  proposal_text_manifest.json
  proposal_audit.txt
notes/
  algebraic_route.txt
  analytic_route.txt
  filter_audit_notes.txt
  filter_audit_and_extensions.txt
scripts/
  audit_source.py
  check_primary_filters.py
  check_abel.py
checks/
  source_audit.json
  primary_filter_results.json
  abel_checks.json
  verification.json
MANIFEST.sha256

BUILD THE REPORT
----------------
With a standard TeX Live installation containing the listed packages:

  pdflatex -interaction=nonstopmode -halt-on-error grh_simplification_report.tex
  pdflatex -interaction=nonstopmode -halt-on-error grh_simplification_report.tex

Packages: geometry, fontenc, lmodern, microtype, amsmath, amssymb, amsthm,
mathtools, booktabs, longtable, tabularx, array, xcolor, enumitem, fancyhdr,
url and hyperref. No external images, shell escape, bibliography processor
or remote assets are required.

REPRODUCE SUPPORTING CHECKS
--------------------------
Python 3.11+; the recorded run used SymPy 1.14.0 and mpmath.

  python scripts/check_primary_filters.py
  python scripts/check_abel.py
  python scripts/audit_source.py --repository /absolute/path/to/ProveIt

The first two scripts write JSON next to their own script files when rerun;
the delivered recorded outputs are in checks/.
The source audit defaults to checks/source_audit.json. It reads only Git
objects at the pinned commit and does not trust the working tree or fetch
missing objects. Alternatively:

  python scripts/audit_source.py --snapshot /path/containing/Analysis

The snapshot must contain all the files listed in evidence/source_manifest.json.
The archive deliberately does not bundle the entire source repository.

INTERPRETING THE CHECKS
----------------------
The primary-filter checks are exact rational finite-dimensional examples.
The recorded run passed 1,601 assertions in 18 record groups. They exercise
the actual mathematical hazards and include negative controls.

The 24 Abel checks evaluate the L-function using Hurwitz zeta, and separately
integrate the periodic discrepancy up to a cutoff, comparing with an analytic
tail bound. Floating-point evaluation is not interval certified.

The source audit verifies hashes, the 803-source-file / 475,310-physical-line
inventory, and textual external consumers. It is not a Lean dependency checker.

The PDF has been compiled and rendered for visual inspection. All general
mathematical claims rest on the written proofs, not on sample computations.

SOURCE LINKS
------------
The PDF contains immutable commit-pinned source links and references.
The complete proposal audit includes exact section anchors and exclusions.
The evidence manifests contain source identifiers and hashes, not a copy of
the original source corpus.
