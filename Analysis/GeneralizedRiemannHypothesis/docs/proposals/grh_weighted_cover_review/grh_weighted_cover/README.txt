GRH PROOF REVIEW: ONE WEIGHTED COVER FOR THE LOCAL FRAME ESTIMATES
================================================================

Start with report.pdf. The editable source is report.tex.

Principal recommendation
------------------------
Replace the shared Gauge.IsShell abstraction by a weighted cover with one
auxiliary gauge per piece. At finite places, index pieces directly by their
denominator ideals. At the real place, retain the existing dyadic pieces.
A single clipped-root interpolation pays for height growth before summation.

The report gives the complete mathematical lemma, its proof, both adapters,
the preserved public bounds, an exclusion audit, and a conservative scope.
The finite ideal-sum/clipped-root argument has an explicitly credited
antecedent in the upstream compact edition. The proposed synthesis removes
the redundant shared multi-gauge and near/far machinery in the readable
edition. It is not a claim of a new proof of RH or of a dramatic reduction
of the entire development.

Status
------
* Source-level review at a pinned revision, with a paper proof of the proposal.
* Exact coefficient identities and nonnegative polynomial certificates checked.
* Source metrics, selected source hashes, and caller searches reproduced.
* PDF compiled and visually reviewed.
* The proposed weighted-cover refactor has NOT been implemented or compiled
  in Lean. No full build or independent kernel replay was run for this review.
* The reported 308-line superseded span is GROSS, not achieved net savings.
  A net reduction in the low hundreds is an implementation estimate.

Source pins
-----------
VladimirReshetnikov/ProveIt:
42fef19fc350f962f2764d4f969997453437fe61

lsernau/grh-lean (compact antecedents):
72fead102f663d5c7a407964a13dc0cf9d977207

Contents
--------
report.tex, report.pdf        Main self-contained report and editable source
Makefile                     Rebuilds the PDF with pdflatex
checks/check_exponents.py    Standard-library exact arithmetic checks
checks/check_sources.py      Reproduces metrics/caller search in a local checkout
checks/exponent_results.json Output of the arithmetic checks
evidence/source_manifest.json  Pinned source hashes and metrics
evidence/compact_manifest.json Compact-source antecedents and hashes
evidence/proposal_exclusion_current.tsv  Twelve current proposal collections
evidence/proposal_text_manifest.json     Indexed proposal-text hashes
evidence/proposal_audit.md    Detailed current and historical exclusion review
evidence/arithmetic_obstructions.md  Why two tempting large shortcuts fail
evidence/weighted_cover_review.md    Separate AI-agent review of the lemma
implementation_plan.md      Concrete integration sequence and acceptance gates
SHA256SUMS                  Checksums of the packaged deliverables

Reproduce the lightweight checks
--------------------------------
python3 checks/check_exponents.py
python3 checks/check_sources.py /path/to/ProveIt

The second command requires the pinned checkout and only reads it. Neither
command verifies Lean proofs. The first command proves no analytic premise:
it verifies the polynomial identities used to certify the numerical margins.

Rebuild the PDF
--------------
make

Requirements: pdflatex and ordinary TeX packages listed in report.tex.
No network access, shell escape, external bibliography processor, or generated
images are needed to compile the report.

Attribution
-----------
The supplied Lean development credits Levent Alpoge with Claude; the readable
and compact editions and their documentation have their own attribution files.
The report explicitly credits the compact finite and real summation arguments.
Source links and commit hashes identify every mathematical input. This archive
contains analysis and verification scripts, not a redistributed Lean repository.
