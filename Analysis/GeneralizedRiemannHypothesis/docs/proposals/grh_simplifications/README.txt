A DETERMINANT OBSTRUCTION AND A DIRECT ABEL ESTIMATE
Two complementary simplifications of the supplied Dirichlet-GRH proof
Source review and implementation proposal -- 27 November 2026

START HERE

Open report.pdf. The editable master is report.tex, which includes the
chapter files in sections/.

Main recommendation:
  Bound the finite congruence-Hom module by a determinant discrepancy.
  Full matrix span makes that module cyclic. Ordinary Frobenius then
  replaces a specially scalar Galois element. This removes the
  prescribed-cyclotomic scalar field from the main-summand interface
  and the exact root-closure obligation at its upstream consumer.
  The global bound improves from n*v_ell(G_D) to v_ell(G_D).

Independent analytic recommendation:
  Truncate the existing bounded-remainder Mellin identity at X=exp(2l).
  Direct Abel summation gives |regularL|<=40l and |regularL'|<=80l^2.
  Keeping the existing public contracts removes the moving-strip
  growth proof without changing its consumers.

SCOPE

Pinned ProveIt commit:
  692a43ef4e7941ecea85df9c591ce2532eea1b97

The exclusion corpus is the 32 proposal bundles at that revision:
  54 TeX +70 Markdown +56 text files =180 files, 1,788,451 bytes.
The report compares mechanisms and identifies the nearest overlaps.
The guide was read as an architectural aid; its own source map refers
to the older commit 7a5bb1e051e4bad127bafe90abbea19764778e32.

The mathematical proofs are complete at paper level. No Lean patch,
kernel rebuild, net line saving, or timing improvement is claimed.
Lean/lake were not available in the execution environment.
The original repository checkout was not modified.

CONTENTS

  report.pdf                    Compiled, visually reviewed report.
  report.tex                    Editable master source.
  sections/*.tex                Proofs, integration, audit, references.
  LEAN_IMPLEMENTATION_PLAN.txt   New lemma contracts and integration order.
  checks/check_abel_estimate.py  Exact finite Abel and scalar checks.
  checks/verify_integral_schur.py Exact exhaustive small-ring examples.
  checks/check_sources.py        Pinned source/proposal audit.
  checks/check_tilting_obstruction.py
                                Counterexample to an excluded shortcut.
  checks/*results*              Recorded successful check outputs.
  audit/source_map.tsv           Declaration/range source locations.
  audit/source_files.json        Whole-file hashes.
  audit/identifier_usage.json    Reproducible identifier-use inventory.
  audit/proposal_text_manifest.json
                                Exact exclusion-corpus hash manifest.
  audit/proposal_inventory.tsv   All 32 existing mechanisms.
  audit/candidate_overlap_search.json
                                Reproducible focused full-text screens.
  audit/proposal_review.txt      Detailed existing-proposal comparison.
  audit/dependency_review.txt    Independent arithmetic dependency review.
  build.sh                      Rebuild PDF and run finite checks.
  SHA256SUMS.txt                 Archive-file integrity manifest.

REBUILD THE PDF AND FINITE CHECKS

Needs Python 3 and a standard TeX Live installation with pdflatex.
All Python checks use only the standard library.

  bash build.sh

The script compiles into build/ and copies the PDF to report.pdf.
The build/ directory and ordinary LaTeX intermediate files are not
needed to read or reproduce the report and are omitted from the ZIP.

VERIFY THE PINNED SOURCE AND EXCLUSION CORPUS

Given a checkout of the pinned ProveIt commit with the GRH subtree:

  python3 checks/check_sources.py --repo /absolute/path/to/ProveIt

This verifies source bytes and ranges, identifier uses, the two
explicit three-lines calls, the 135-physical-line analytic target
region, and the 180 proposal text files and focused keyword screens.
135 counts a replacement region including comments and spacing;
it is not 135 lines of net savings.

You may also pass the repository path to build.sh:

  bash build.sh /absolute/path/to/ProveIt

Full Lean integration is future implementation work described in
LEAN_IMPLEMENTATION_PLAN.txt. The scripts in this archive do not
claim to establish correctness of the entire supplied proof.

PROVENANCE

Primary source:
  https://github.com/VladimirReshetnikov/ProveIt
  Analysis/GeneralizedRiemannHypothesis

The supplied source credits the mathematical proof to Levent Alpoge
with Claude. This archive is a new analysis and simplification proposal,
not a copy of the entire proof or its existing proposals.
The references, hashes, and immutable links identify the analyzed text.
Classical algebraic/analytic ingredients are proved in the report;
originality is claimed only relative to the inspected proposal corpus.
