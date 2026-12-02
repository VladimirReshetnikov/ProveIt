OPTIMAL SAMPLE COMPLEXITY FOR INTEGER GAUSSIAN SOURCE RECOVERY
Research manuscript prepared for Vladimir Reshetnikov
1 December 2026

START HERE
==========
Read paper.pdf (16 pages). The complete editable source is paper.tex together
with notes/lower_bounds.tex, notes/known_order.tex, and the figure in figures/.
The ZIP includes the proofs, exact-arithmetic examples, numerical demonstrations,
their saved outputs, a source manifest, a proof audit, and build instructions.

MAIN RESULTS
============
Let X = A Z, where A is an integer matrix with determinant +1 or -1 and the
coordinates of Z are independent centered Gaussians with positive variances.
Assume that the largest variance divided by the smallest is at most kappa.
Recovering A means recovering it up to signs and permutations of its columns.
Coefficient magnitudes are unrestricted. All logarithms below are natural.

1. Optimal uniform sample order (Theorem 1.1; detailed proofs in Sections 4-5):

       M_*(n, kappa, delta) = Theta(n + kappa log(n/delta))

   for n >= 2, kappa >= 1, and 0 < delta <= 1/8. Explicit bounds are

       (n + kappa log(n/delta))/6 <= M_*

       M_* <= ceil(max(128(n log(9) + log(4/delta)),
                      14 kappa log(16 n^2/delta))).

   The upper bound is achieved by a global minimizer of the integer
   product-variance criterion (the profiled Gaussian likelihood). The lower
   bound holds for every estimator, even with the variances and a causal order
   supplied. There is no polynomial-time claim for the general optimizer.

2. Exact adversarial covariance radius (Theorem 1.2 and Section 3):

       rho_kappa = 1/sqrt(1 + 4 kappa).

   If (1-alpha) Sigma <= S <= (1+alpha) Sigma in the positive-semidefinite
   matrix order and alpha < rho_kappa, the correct basis uniquely minimizes
   the criterion modulo signs and row permutations. At equality it remains
   optimal but may tie. At every alpha strictly above the radius and below 1,
   an incorrect basis can win, already in dimension two.

3. Efficient recovery with a supplied causal order (Theorems 6.1 and 6.3):
   For X = B X + epsilon with integer strictly lower triangular B in that
   order, successive regression on already recovered source coordinates,
   followed by nearest-integer rounding, recovers B in O(M n^2 + n^3) real
   arithmetic operations at the same optimal sample order. It also has the
   same sharp deterministic covariance radius. No variance parameters are
   required as algorithm inputs.

4. Further consequences: a graded score gap bounds the number of incorrectly
   recovered source rows; unknown means cost one observation; source variances
   admit ordinary relative-error estimates after recovery; and a finite exact
   global optimizer exists for rational positive definite covariance inputs.

SCOPE AND NOVELTY
================
This is a candidate new theorem package extending the inspected ProveIt paper
"Integer Structure Makes Gaussian Causality Identifiable" (30 November 2026).
The source is pinned at ProveIt commit
56e6db45775ae9f89aa70c3a2a6f68da11a805c8. Its path is

docs/theorems/packages/probability-and-statistical-mechanics/
research_theorems_2026-11-30/causal_lattice/causal_lattice.tex

The requested web catalog was inspected, including its lattice-decomposition
material. source_manifest.json records exact source URLs, Git blob IDs, related
work, and the scope of the review. The new proofs do not depend on a recent
unverified lattice theorem or on RH/GRH. Catalog comparison and targeted
literature checks do not establish global novelty or priority. No independent
human peer review or proof-assistant verification is claimed.

The exact sample claims concern the ideal Gaussian real-observation model.
Unbounded mixing coefficients can require increasing measurement precision.
The arithmetic operation count is not a coefficient-independent bit-complexity
bound. The known-order implementation uses floating-point NumPy operations;
its integer triangular inversion is exact. Its outputs are demonstrations,
not universal finite-precision certificates. The sharp radius is for the stated
criterion and the stated algorithm, not for all conceivable robust estimators.

FILES
=====
paper.pdf                         Compiled 16-page manuscript
paper.tex                         Main LaTeX source
notes/lower_bounds.tex            Complete minimax converse proofs
notes/known_order.tex             Efficient algorithm and its proof
figures/sharpness_and_samples.*   Formula-based vector PDF and raster PNG
code/exact_integer_basis.py       Exact rational finite global optimizer
code/verify_integer_recovery.py   Rational checks and optional Monte Carlo
code/known_order_recovery.py      Known-order regression/rounding estimator
code/verify_known_order.py        Four seeded numerical demonstrations
code/make_figures.py              Reproduce the figure and sample-bound table
verification/verification.json   Results of exact checks and Monte Carlo status
verification/row_reversal.csv    Gaussian row-reversal simulation results
verification/known_order_verification.json
                                Numerical algorithm results and diagnostics
verification/sample_bounds.csv  Evaluations of proved sample-bound formulas
source_manifest.json             Pinned source references and review scope
proof_audit.txt                  Independent reasoning and implementation audit
environment.json                Versions and validation facts for this release
requirements.txt                Pinned optional numerical/plotting dependencies
build.py                         Standard-library-only PDF build helper
SHA256SUMS                       Checksums of all other packaged files

REPRODUCING THE CHECKS
=====================
Use Python 3.11 or newer for the pinned numerical dependencies (the exact
standard-library checks also support Python 3.10). Run these commands from
the extracted package root.

Exact rational examples only, with no third-party Python dependency:

    python3 code/verify_integer_recovery.py --skip-monte-carlo

This checks three sharp-boundary cases using complete global enumeration,
one nontrivially mixed example, and 35 graded-gap star examples. Fractions,
determinants, score comparisons, and enumeration bounds are exact. Resource
guards in the optimizer raise explicit errors rather than silently truncating
its mathematically complete search. It is intended for small examples.

For the numerical demonstrations and the formula-based figure:

    python3 -m pip install -r requirements.txt
    python3 code/verify_integer_recovery.py
    python3 code/verify_known_order.py
    python3 code/make_figures.py

The first command after dependency installation also runs 15 seeded Monte
Carlo cases with 30,000 trials each. The four known-order demonstrations cover
path cancellation, a large coefficient, a dense eight-variable system, and
unknown means. Saved outputs in this archive report successful exact example
assertions and exact integer coefficient recovery in all four numerical cases.

These programs overwrite their corresponding outputs in verification/ and
figures/. Seeds are fixed, but floating-point results and PDF metadata can vary
across library versions or platforms. Simulations illustrate the theorem;
the mathematical guarantees are established by the manuscript's proofs.

BUILDING THE PDF
================
A functioning TeX Live or MiKTeX installation is needed, with pdfLaTeX and the
standard packages named in paper.tex. latexmk is used if available. Otherwise
the helper runs pdfLaTeX three times to settle cross-references.

    python3 build.py

The helper creates build/ and copies the finished manuscript to paper.pdf.
It does not download TeX packages. The already compiled PDF is included, so
building is optional. The figure is already included; no Python numerical
dependencies are needed merely to build the manuscript.

INTEGRITY
=========
Before regenerating any files, a system with sha256sum can check the release:

    sha256sum -c SHA256SUMS

These checksums identify the delivered bytes, not subsequent regenerated files.
The enclosing ZIP was also checked for CRC errors and required source files.

OPEN QUESTION
=============
Can the optimal sample order be attained by an efficient algorithm when the
causal order is unknown, or for arbitrary integer unimodular mixing? The paper
does not resolve this computational question.
