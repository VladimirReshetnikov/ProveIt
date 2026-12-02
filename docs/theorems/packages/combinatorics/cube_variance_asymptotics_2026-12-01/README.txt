ALL-ORDER VARIANCE ASYMPTOTICS ON THE BOOLEAN CUBE
Research archive prepared for Vladimir Reshetnikov
December 1, 2026

Main deliverable
  cube_variance_asymptotics.pdf
  cube_variance_asymptotics.tex and sections/*.tex

RESULT
For fixed k >= 4, let a_k(N) be the minimum conditional variance of
the sum of N uniform signs in a nonempty cube cell whose indicator
has real Fourier degree at most N-k. The manuscript proves

  a_k(N) = 3 + c_k/N + O_k(log(N)/N^2),
  c_k = 3 Lambda_(k-3),

where Lambda_m is the minimum, over intervals I of length one containing
zero, of the norm of differentiation at zero on degree-at-most-m
polynomials vanishing at zero and bounded by one on I.

Every c_k is an effectively specifiable real algebraic number, and
c_k/k -> 6. The first previously unspecified coefficient is

  c_6 = 12.755437215150399019766969234125...

Its exact expression and global optimality certificate are in the paper.
For complement-invariant cells and odd N, the six-level coefficient
is exactly 18. Thus the symmetry penalty is (18-c_6)/N to first order.
In even dimensions the symmetry-restricted minimum is strictly above 4.

WHAT THIS EXTENDS
ProveIt's incoming boolean_cube_variance.zip asks whether the leading
limit exists for each k >= 6 and how its constants grow. The theorem
answers that question with an exact variational formula and a quantitative
remainder. The pinned input source is documented in sources.json.

The essential external theorem is Kuperberg-Lovett-Peled (2017),
Theorem 1.6: small exact t-wise uniform permutation sets. The other
three repositories in the request were inspected during selection;
their number-theoretic and complexity announcements are not premises.

CONTENTS
  sections/           Full mathematical proofs, including the symmetry gap.
  code/               Standard-library exact checks and optional figure code.
  data/               Rational interval certificate for the algebraic constant.
  verification/       Recorded exact-check results and run receipt.
  figures/            Scientific figure in PDF and PNG formats.
  sources.json        Exact source URLs, commits, blob and content hashes.
  LITERATURE_REVIEW.txt
                      Scope of the literature and prior-work comparison.
  PROOF_REVIEW.txt    Internal mathematical review and dependency boundaries.
  SHA256SUMS.txt      File integrity manifest.

REPRODUCE
  python3 code/run_checks.py

No third-party Python packages are needed for the exact checks.
For figures only: install requirements-figures.txt, then run
  python3 code/make_figures.py

To rebuild the PDF:
  latexmk -pdf -interaction=nonstopmode -halt-on-error cube_variance_asymptotics.tex

SCOPE
The N-asymptotic is for fixed k. The conclusion c_k/k -> 6 is a second
limit after the fixed-k constants have been defined. These are single-cell
variance statements, not average bounds over an arbitrary partition.
The construction is an existence proof; no efficient KLP-family algorithm
is provided. Polynomial-cardinality cells can be extremely rare events.

The complete mathematical proof is supplied, with internal independent
reviews and exact finite checks. It is not a Lean formalization or an
externally refereed paper. The result resolves the stated source question;
worldwide priority and broad breakthrough status are not certified.
