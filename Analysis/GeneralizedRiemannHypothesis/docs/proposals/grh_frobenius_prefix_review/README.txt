FROBENIUS DESCENT MODULO THE FINAL PRECISION
A local simplification of the RH/Dirichlet GRH development
28 November 2026

SOURCE SNAPSHOT

Repository: https://github.com/VladimirReshetnikov/ProveIt
Revision: 90cbcfd64f275b6e53d7bbf773391cbf0b127809
Subtree: Analysis/GeneralizedRiemannHypothesis

START HERE

Read grh_frobenius_prefix_review.pdf. The complete editable report is
grh_frobenius_prefix_review.tex, with two section sources in sections/.

RESULT AND STATUS

The proposal extends an unpaid height/Frobenius step already present inside
exists_z_pow_mem_liftIdeal to a finite profile of local jump bounds. Keep the
final modulus p^(K+1) fixed; clear the coordinate once, after the descent.

On an unramified chart E=z+p, with global upper jump bound omega and upper bound
omega' at the next J Frobenius letters, let K=s+t. For p>=3, the sufficient bound

  p[omega+(p^J-1)omega'] <= (p^2-3p+1)K p^J

implies KillsCokernel i s t, i.e. the mixed annihilator p^s E^t.
The report proves a sharper floor-and-factorial certificate and a nonconstant
profile version. For p>=7 a convenient condition is

  K >= 2 omega'/(p-1) + 2 omega/p^(J+1).

This removes the factor proportional to J in the thin-window coefficient of
the existing unramified bound. Coefficientwise improvement of the CLOSED bound
holds for p>=5; p=3 remains valid but is not uniformly better than the old bound.

The mixed endpoint unifies uniform and finite-prefix unramified killers.
Ramified descent and depth preparation still have live consumers. No net
whole-repository line reduction or improved final GRH error exponent is proved.
The additive candidate can increase the source size before refactoring.

The mathematics was reviewed independently and checked against the existing
source lemmas. The Lean candidate is UNCOMPILED. No full GRH build, kernel replay,
or axiom check was performed in this review. No repository changes were submitted.

CONTENTS

grh_frobenius_prefix_review.pdf
  Typeset report with source links, proof, integration plan, limitations, and
  an 18-row proposal-exclusion matrix.

grh_frobenius_prefix_review.tex
sections/frobenius_prefix_theorem.tex
sections/proposal_exclusions.tex
  Complete editable LaTeX sources.

formal/FrobeniusPrefixCandidate.lean
  Uncompiled additive Lean candidate for the constant-prefix CLOSED-budget
  route and shared mixed endpoint. The exact named floor certificate and the
  nonconstant/cyclic variants are proved in prose, not implemented in this file.

formal/integration_plan.txt
  Consumer migration plan and precise conditions for claiming actual savings.

formal/LICENSE.source.txt and formal/NOTICE.source.txt
  Upstream license and attribution for adapted source portions.

checks/check_frobenius_killer.py
checks/check_frobenius_killer_results.json
  Reproducible, exact-integer arithmetic checks. All 4,267,348 recorded checks
  passed; these are not Lean or period-ring verifications.

checks/audit_sources.py
evidence/source_manifest.json
  Reproducible pinned source hashes, physical line counts, complete inventory
  of proposal TEX/MD/TXT files, and textual symbol occurrences. Occurrences
  include comments and are NOT an elaborated Lean dependency graph.

evidence/proposal_audit.txt
evidence/novelty_and_consumer_audit.txt
evidence/independent_arithmetic_review.txt
  Detailed research audits. These were prepared before the final report and
  preserve research notes; the report's scope qualifications control.

evidence/proposal_prose_manifest.json
evidence/novelty_prose_manifest.json
  Complementary audit inventories: selected main prose (65 files), and all
  33 TEX plus 32 Markdown files. The source manifest additionally inventories
  all 96 TEX/Markdown/plain-text files without asserting every test log was
  semantically reviewed.

checksums.sha256
  SHA-256 hashes of all deliverable files except this checksum file itself.

REPRODUCTION

1. Rebuild the report in a normal TeX Live installation with Latin Modern:

     sh build_report.sh

   Equivalent: run pdflatex -interaction=nonstopmode -halt-on-error
   grh_frobenius_prefix_review.tex twice. Only standard LaTeX packages are used.

2. Rerun the arithmetic checks, using Python 3 without third-party packages:

     python3 checks/check_frobenius_killer.py

   This replaces checks/check_frobenius_killer_results.json with fresh results.
   It can take several seconds; all numerical computations are exact.

3. Regenerate the source inventory in an existing clean checkout at the pin:

     python3 checks/audit_sources.py --repo /absolute/path/to/ProveIt

   The script refuses a different HEAD or tracked changes in the inspected
   subtree. It does not change the checkout or fetch anything.

4. To attempt formal integration, use the repository's Lean 4.35.0 and pinned
   Mathlib environment. Build the dependencies, then run from Lean/grh:

     lake env lean /absolute/path/to/this/archive/formal/FrobeniusPrefixCandidate.lean

   This step was NOT run here. Treat any elaboration issues as remaining work.
   After migration, rebuild Main and repeat the repository's axiom checks.

The report claims distinctness from the proposal corpus at the exact snapshot,
not historical priority over the entire mathematical literature.
