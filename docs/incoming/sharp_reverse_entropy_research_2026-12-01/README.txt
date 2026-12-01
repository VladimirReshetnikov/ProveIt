SHARP FINITE-SUM REVERSE ENTROPY POWER
Research package, December 1, 2026

MAIN RESULT

Fix a dimension n. Let C(n,m) be the supremum of

  N(sum_i sqrt(lambda_i) X_i) / sum_i lambda_i N(X_i),

over at most m independent centered isotropic log-concave vectors in R^n,
with positive lambda_i summing to one. N(X)=exp(2h(X)/n)/(2*pi*e).
Using the sharp entropy minimum and equality classification in OpenAI/math
family 101 as an accepted theorem, this paper proves

  lim_(m -> infinity) m^2 log((2*pi/e)/C(n,m)) = 9/[2(n+2)].

It also proves a full characterization of extremizing arrays, a positive
finite-m gap, necessary near-optimal weight structure, explicit determinant-
one covariance normalization, and an additive-noise channel application.

START HERE

  sharp_reverse_entropy.pdf   Compiled 17-page research paper.
  sharp_reverse_entropy.tex   Main LaTeX source.
  sections/upper.tex          Matching construction and entropic Edgeworth step.
  sections/capacity.tex       Companion capacity application.

  code/verify_entropy.py      Exact symbolic checks and numerical illustrations.
  code/build_pdf.py           Offline LaTeX build helper.
  results/verification.json   Executed algebra and quadrature results.
  results/entropy_values.csv  Numerical values for explicit scalar witnesses.
  results/build_summary.json  PDF compilation receipt.
  results/pdf_quality.json    Rendered-page layout review.
  figures/entropy_gap.pdf     Vector plot used in the manuscript.
  figures/entropy_gap.png     Preview of that plot.

  notes/source_audit.json                 Pinned source files and audit scope.
  notes/repository_provenance.json        Four-repository survey pins and roles.
  notes/independent_proof_audit.txt        Separate mathematical proof review.
  notes/independent_finite_m_audit.txt     Additional asymptotic proof review.
  notes/capacity_bibliography_audit.txt    Primary-source bibliography check.
  notes/formalization_plan.txt            Explicit proof dependencies and scope.
  notes/novelty_and_scope.txt             Prior work and limits of novelty search.
  notes/capacity_full_notes.txt           Extended derivations for the application.
  SHA256SUMS.txt                          File-integrity manifest.

REPRODUCE

Use Python 3 with NumPy, SciPy, SymPy, and Matplotlib installed:

  python3 code/verify_entropy.py
  python3 code/build_pdf.py

The second command requires an installed TeX Live distribution including
pdflatex, Latin Modern, AMS packages, geometry, microtype, hyperref, and xurl.
It builds entirely offline. On an ordinary complete TeX installation,
running pdflatex on sharp_reverse_entropy.tex three times is also sufficient.
The figure files are supplied, so rebuilding the PDF does not require
regenerating the numerical plot. requirements.txt records the package versions
used for the recorded checks.

STATUS AND EXACT SCOPE

This is a proved mathematical consequence of the explicitly accepted source
theorem and cited classical results. It is not a Lean proof or a kernel-
checked formalization. The exact checks validate finite algebra used in the
argument; the floating-point integrations illustrate explicit examples and
are not rigorous interval certificates or proofs of the asymptotic result.

The scalar constant 2*pi/e was already known. The candidate contribution is
the exact optimal finite-sum correction and the extremizing-array structure.
No matching statement was located in the source and literature searches,
but historical priority and peer-reviewed significance are not certified.

The finite-m optimum is taken over isotropic/covariance-matched sums, exactly
as defined in the paper. It is not the different minimax problem in which
separate arbitrary affine maps are optimized after the inputs are specified.
Dimension is fixed. No formula for every finite C(n,m), growing-dimension
uniform remainder, or effective compactness modulus is claimed.

The mathematical premise comes from OpenAI/math family 101, commit
3344da59991ed94f9ba711217b29c1d760badfa6. The other requested repositories
informed the survey and duplication checks, not the final proof dependency.

