CHOOSE THE FAR CUTOFF
A local Laplace shortcut for the theta-lift proof of Dirichlet GRH
Review of the ProveIt development, 27 November 2026

RECOMMENDATION

Keep the distant remainder R_Q(x_1) - rho R_1(x_1) signed. Fix the ranks,
number field and sparse place set first; then use a positive fixed-rate Gamma
average to choose x_1 = floor(exp(W)), with V <= W <= 2V. Local holomorphy of
the centered Laplace transforms yields an exponentially small upper bound
uniformly in the already fixed coefficient rho. The arithmetic constructor
can be completed at that W without changing rho.

This removes the requirement for a quantitative pointwise PNT for the far
remainder in this proof branch. Quantitative prime-distribution results used
to construct auxiliary primes remain. Net Lean source savings are unmeasured.

START HERE

report.pdf             Compiled 13-page mathematical report.
report.tex             Complete editable LaTeX source, including two proofs
                       of the selection principle, exact integration details,
                       nonduplication analysis and implementation plan.
lean/SignedFarCutoff.lean
                       Candidate signed arithmetic bridge, adapted from the
                       existing proof. NOT compiled. No proof placeholders.
audit/proposal_catalog.txt
                       Mechanism review covering all 32 proposal directories.
audit/novelty_review.txt
                       Detailed comparison with the nearest existing ideas.
audit/proposal_manifest.json
                       All 54 reviewed proposal TEX files and their hashes.
audit/source_manifest.json
                       Pinned source files, counts and import contracts.
audit/arithmetic_source_anchors.json
                       Verified declaration locations and source permalinks.
audit/source_checks.json
                       Actual output of the source verifier.
audit/analytic_review.txt
                       Adversarial check of the analytic argument.
checks/check_gamma_cutoff.py
                       Exact symbolic and high-precision regression checks.
checks/gamma_checks.json
                       Actual result: 6,310 passing examples, plus negative
                       controls. These examples are not a theorem proof.
checks/verify_sources.py
                       Standard-library source inventory and contract checks.
requirements.txt       Python dependencies for the mathematical regressions.
LICENSE, NOTICE        License and source attribution.
SHA256SUMS             Integrity hashes for the archive contents.

REVIEWED SOURCE

Repository: https://github.com/VladimirReshetnikov/ProveIt
Pinned commit: 6e1b236f34f7840c014fac93343746acfa69223b
Root: Analysis/GeneralizedRiemannHypothesis

The review covers the readable Lean proof and the requested guide/proposal
corpus. It is a targeted analysis of the analytic endpoint and its arithmetic
dependencies, not a line-by-line re-verification of all 476,136 Lean source
lines. Nonduplication is relative to the 32 directories at the pinned commit;
no historical-priority claim is made for Gamma averages or Cauchy's estimate.

REPRODUCE

From this directory, with Python 3 and Git available:

  python3 checks/verify_sources.py /path/to/ProveIt --output audit/source_checks.json

The checkout must contain the pinned Git objects and the requested sparse
paths. For the independent mathematical checks, install the versions in
requirements.txt if they are not already available, then run:

  python3 checks/check_gamma_cutoff.py --output checks/gamma_checks.json

The script uses rational arithmetic and symbolic integration/differentiation
for exact identities. Numerical checks use 85 decimal digits and relative
tolerance 1e-72; no absolute tolerance masks exponentially small quantities.

To rebuild the PDF with a standard TeX Live installation:

  latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

No external image, bibliography or data file is needed for the report.
To check the integrity of the delivered files on Linux:

  sha256sum -c SHA256SUMS

STATUS AND LIMITS

The mathematical replacement is proved in the report, including uniformity
in rho, symmetric floor comparison and arithmetic order of choices. The
Lean companion implements only the proposed signed bridge. Lean is not
installed in the review environment, so that file was not compiled; the
selection theorem and constructor refactor have not been formalized here.

Source checks establish the inventory, hashes, declarations and dependency
facts used in this review. Numerical checks are regression evidence only.
Neither is a new kernel check of the original GRH development or this
proposed refactor. No GitHub repository modifications were made.

The existing direct-Perron proposal already targets the old Tauberian
application. Its savings must not be counted twice. The new contribution is
the weaker local analytic interface and the freedom to choose a favorable
signed distant cutoff after fixing the arithmetic coefficient.
