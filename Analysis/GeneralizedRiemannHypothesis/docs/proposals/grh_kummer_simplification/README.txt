KUMMER CHARACTERS BEFORE COMMUTATORS
==================================

An analysis and new structural simplification proposal for
VladimirReshetnikov/ProveIt, at commit
42fef19fc350f962f2764d4f969997453437fe61.

START HERE
----------
report.pdf                 Complete 16-page analysis and source audit.
report.tex                 Editable LaTeX source, with pinned source links.
concise_replacement.pdf     Three-page proposed mathematical exposition.
concise_replacement.tex     Editable standalone source of that exposition.

RECOMMENDATION AND LIMIT
------------------------
Form ordinary Kummer characters on the subgroup fixing all roots of unity,
take the finite derivative/character sum there, and only then form the
commutator cocycle:

  kappa_S(g) = theta(gamma)^(-1) c_S([gamma,g]).

The pointwise comparison with the existing construction is proved in the
report. It does not invoke the old global cocycle theorem and therefore
supports an acyclic port. It preserves the public arbitrary-gamma interface.
The local principal-unit, Frobenius/inertia, and bottom-class calculations
remain essential.

This is a conceptual simplification and a precise implementation proposal,
not a completed integrated replacement or a demonstrated large net source
reduction. Roughly 90-110 physical lines are the immediately displaced gross
region, before charging the new adapters. No fresh complete ProveIt build or
independent kernel replay of RH/GRH was performed for this report.

CHECKED LEAN COMPONENTS
-----------------------
lean/CommutatorDescent.lean
  Denominator-free commutator cocycle, restriction formula, and the unique
  normalized extension when chi(gamma)-1 is a unit.

lean/TorsionEigenlift.lean
  Optional finite-level scalar-defect removal: canonical eigenvector lift,
  representative independence, and commuting eigenrelations.

Both compiled with Lean 4.35.0 and Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679.

The delivered Lake project was elaborated and built with both libraries as
default targets. Direct Lean invocations also printed the axiom inventories.
logs/ records the actual commands, versions, outputs, source hashes, and
scope. Only standard Lean axioms occur in the printed dependency sets.
See lean/README.txt and run `sh lean/run.sh` to reproduce; the first run
requires the standard Lean tools and access to the pinned dependencies.

REPRODUCING THE DOCUMENTS
-------------------------
With a complete TeX Live installation, run twice for each document:

  pdflatex -interaction=nonstopmode -halt-on-error report.tex
  pdflatex -interaction=nonstopmode -halt-on-error concise_replacement.tex

The sources use standard article, AMS, Latin Modern, geometry, booktabs,
tabularx/longtable, xcolor, microtype, fancyhdr, enumitem and hyperref packages.
No BibTeX or external figures are needed.

For the incomplete Debian TeX database encountered during this task, the
optional tools/compile_pdf.py repairs only local format/font-map caches:

  python3 tools/compile_pdf.py /absolute/path/report.tex --passes 2
  python3 tools/compile_pdf.py /absolute/path/concise_replacement.tex --passes 2

The wrapper does not install packages or change system files. On other
platforms use the ordinary pdflatex commands above.

AUDITS AND SANITY CHECKS
------------------------
Run the dependency-free finite-model checks:

  python3 checks.py --output audit/sanity_checks.json

They check small affine groups and scalar eigenlifts, and exhibit the
nonunit-gap and local-restriction counterexamples. They are sanity checks,
not substitutes for the general Lean proofs or the arithmetic integration.

To reproduce the source inventory and constructor-consumer searches:

  python3 audit/source_audit.py /absolute/path/to/ProveIt audit/source_audit.json

The repository must be at the exact reviewed commit, with
Analysis/GeneralizedRiemannHypothesis/Lean/grh available. The script checks
the pin and reports lexical counts, source hashes, token consumers, and an
import path. It is not a Lean declaration-dependency checker.

audit/proposal_audit.txt and audit/proposal_audit.json record the
nonduplication review. The 12 current packages, 244 files, and retained
historical mechanisms were treated as exclusions. The 62 directory labels
in the conservative historical inventory are not 62 distinct proposals.
Reading depths and primary versus secondary historical evidence are explicit.

audit/background_review.txt and audit/rejected_alternatives.txt preserve
the supporting source checks that ruled out other tempting directions.
audit/sources.json records the principal immutable URLs and source hashes.
SHA256SUMS records the contents delivered in this archive.

Attribution: the repository attributes the underlying proof to Levent
Alpoge with Claude. This archive supplies a separate analysis and proposed
reorganization; it does not claim authorship of that underlying proof.
