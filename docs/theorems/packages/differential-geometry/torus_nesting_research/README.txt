NESTED OPTIMAL SHAPES ON THE CUBIC THREE-TORUS
Prepared for Vladimir Reshetnikov, November 30, 2026

START HERE
  torus_nesting.pdf              Complete research manuscript and proofs.
  torus_nesting.tex              Main editable LaTeX source.
  sections/exact_phase_selection.tex
                                Detailed proof of the strongest local theorem.

MAIN RESULTS
  1. Near each cubic-torus isoperimetric transition, the minimum weighted
     perimeter of ANY finite nested stack is exactly the smaller of the
     two common-branch perimeter sums. The existential neighborhood is
     independent of the number of layers and their positive weights.
  2. The transition penalty has sharp leading coefficients 3/2 and pi.
     Two equally weighted, symmetrically placed levels select tubes at
     BOTH transitions, for sufficiently small volume separation.
  3. Closed formulas give the least possible nesting defect of every pair
     of isoperimetric regions. A quantitative stability argument converts
     it to a positive weighted perimeter penalty.
  4. For every 1<p<infinity, the profile-based Dirichlet p-energy relaxation
     is exact if and only if V<=4*pi/81. Above that volume its gap from
     the genuine variational minimum is strictly positive. The BV p=1
     endpoint remains exact for all V in (0,1).

PREMISES AND STATUS
  As requested, the cubic-torus isoperimetric classification in openai/math
  is accepted as correct. The exact upstream snapshot and the classical
  analytic dependencies are recorded in source_manifest.json and the PDF.
  The other two requested repositories were examined, but no theorem from
  them is required by the selected deductions.

  These are human-readable proofs, internally checked in separate proof
  reviews. They are not an externally peer-reviewed publication or a new
  Lean formalization. No Lean kernel verification is claimed for this note.
  The general nesting obstruction is established prior work. The precise
  formulas and threshold are proposed contributions; historical novelty
  and major-breakthrough status have not been established by the search.

REPRODUCING THE FILES
  Python 3 with the packages in requirements.txt and a normal LaTeX
  installation are sufficient.

  From this directory:
    python3 scripts/verify_and_plot.py
    python3 scripts/build_pdf.py

  The first command regenerates the figures, verification.json, and the
  numerical model table. The second compiles the manuscript three times
  to resolve references and the contents. All figures are already included,
  so rebuilding the PDF alone does not require rerunning the numerical work.

OTHER FILES
  figures/                     PDF and PNG figures used in the manuscript.
  results/verification.json    Symbolic checks and numerical illustrations.
  results/spectral_table.csv   Scalar model values and explicit trial bounds.
  proof_audit.txt              Precise checks and boundaries of the claims.
  source_manifest.json         Pinned source identity and bibliography URLs.
  results/pdf_quality.json     Final PDF layout checks.
  SHA256SUMS                   Checksums for the distributed package files.

NUMERICAL AND EFFECTIVITY BOUNDARIES
  - No numerical radius for the exact local phase theorem is certified.
  - The fixed-volume quadratic stability constants are not numerically given.
  - Spectral numbers are floating-point approximations to the scalar model,
    not values of the true torus optimum above 4*pi/81.
  - The code is a formula check and illustration, not a proof verifier.
  - The weighted nested-perimeter problem is not ordinary double-bubble
    perimeter: a shared boundary carries every applicable weight.

The package does not use noncomputable thermal-equilibrium constructions.
