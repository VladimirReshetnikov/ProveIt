GAUSSIAN DOMINATION AND BALANCED SETS
====================================

A source-specific proposal to shorten the archimedean spanning argument in
VladimirReshetnikov/ProveIt, Analysis/GeneralizedRiemannHypothesis.

Pinned source commit:
  6e1b236f34f7840c014fac93343746acfa69223b

Start with report/report.pdf. Its editable LaTeX source is report/report.tex;
report/verification.tex is a small included status table.

RECOMMENDATION

1. Replace the selected orthonormal common-kernel frame and sphere-density
   calculation by the full orthogonal projector and a Gaussian negative-
   moment bound. The old constant 36 and exponent 99*n*(j+1) are preserved.

2. Replace the exact inducedLength/realDepth calculation by this observation:
   a complex balanced set omitting c!=0 lies in the open disk of radius |c|.
   The existing matrix-size contradiction supplies the omitted c=1/T, giving
   the same far-implies-deep shell estimate directly.

3. Optionally identify the floor Haar measure by explicit dual-column
   coordinates. This removes Gaussian normalization, but formal reindexing
   costs make its net line saving less certain.

The first two changes touch 496 existing physical lines including their
shell caller. The optional third touches 189 more. These are gross reviewed
source regions, NOT measured net deletions. One 35-line helper is already
unused and is separately identified. The full main-theorem port has not
been implemented or built.

CONTENTS

report/
  report.pdf, report.tex, verification.tex
  compile.log                    Successful final LaTeX build output.

formal/
  BalancedCore.lean              Balanced omission, exact complex volume,
                                scalar shell bound, ENNReal inverse area,
                                and universal Gaussian scalar budget.
  ProjectionCore.lean            Pairing, constraint and norm identities
                                for the explicit projection witness.
  *.compile.log                 Lean outputs with printed axiom audits.
  check_results.json            Compiler version, revisions and source hashes.
  check_components.py           Re-run standalone component checks.
  lakefile.toml, lean-toolchain  Portable pinned Lean project.
  README.txt                    Exact formal scope and instructions.

checks/
  projection_gaussian_checks.py Exact rational-complex examples, scalar
                               quadrature, and symbolic exponent checks.
  projection_gaussian_checks.json
  requirements.txt

audit/
  source_audit.py                Reproduce source counts, lexical references,
                                source hashes and proposal text inventory.
  source_audit.json
  proposal_audit.txt             All 32 existing packages and future-direction
                                exclusions; includes final novelty addendum.
  period_independent_review.txt  Why arbitrary CM-period retuning breaks the
                                separately calibrated second-moment ratio.

notes/
  heisenberg_coordinate_details.txt
                                Exact signed-conjugated coordinate formula
                                supporting the optional third change.

SHA256SUMS                      Digests of all packaged files except itself.
Makefile                        Convenience build/check targets.

REPRODUCTION

PDF (requires a standard TeX Live setup with latexmk, TikZ, xurl and Latin Modern):
  make pdf

Finite checks (requires Python, sympy and mpmath):
  python3 -m pip install -r checks/requirements.txt
  make checks

Source audit (requires a local ProveIt checkout at the exact pinned commit):
  python3 audit/source_audit.py /path/to/ProveIt audit/source_audit.json

Standalone Lean:
  Follow formal/README.txt. A normal Elan/Lake setup can fetch the pinned
  dependency and build both files. A pre-existing exact-version cache can
  also be used without changing its source checkout.

Hash verification from this directory:
  sha256sum -c SHA256SUMS

SCOPE

The two delivered Lean files compiled successfully with Lean 4.35.0 and
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Eleven printed theorem axiom
reports use only propext, Classical.choice and Quot.sound. No sorryAx or
new axiom is introduced.

The Gaussian measure theorem is proved mathematically in the report; its
full Lean port, project-specific stableProducts balance, the common-kernel
projector constructor and the GRH application wrappers remain implementation
work. Finite checks are supporting evidence, not proofs of universal results.

This package analyzes the supplied source development. It is not a new
independent certification of the complete RH/Dirichlet-GRH proof, and does
not claim a full-project build or a measured whole-proof speedup.
