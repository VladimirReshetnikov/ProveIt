REMOVING THE PARITY RESTRICTION IN NUMERICAL-RANGE TRACE FORMULAS
December 1, 2026

MAIN RESULT

For every bounded operator A on a complex Hilbert space, every
Hilbert-Schmidt perturbation E, every integer k >= 2, and every scalar f
holomorphic near K = closed convex hull of W(A) and W(A+E),

 |Tr R_k(f;A,E)| <= (c_k/k!) ||E||_HS^k max_K |f^(k)|,

where c_k = 4 for odd k and c_k = 2 for even k. R_k is the kth Taylor
remainder of the holomorphic operator functional calculus. A single
complex measure on the planar boundary of K represents these traces
for every f, with total variation at most (c_k/k!) ||E||_HS^k.

The constant is independent of dimension and derivative order. The
paper also proves a rectangular cyclic-resolvent estimate, mixed trace
derivative bounds, all-order regularized Fredholm determinant bounds,
and a third-order 2x2 example showing that constant one is impossible.

WHAT IS NEW RELATIVE TO THE REPOSITORY

The predecessor numerical_range_trace_measures_2026-12-01 proves the
corresponding measure theorem for positive even orders, and explicitly
leaves the odd-order Hilbert-Schmidt trace bound on the same hull open.
This paper supplies it with the uniform constant 4. The core proof uses
the positive boundary representation in web family 325.2 on just one
resolvent factor, then uses the predecessor's open-chain estimate.
Only one similarity condition number is paid, regardless of k.

ASSUMPTIONS AND LIMITS

The repository's claimed theorems are accepted as the user requested.
The exact accepted inputs are stated in Section 1 of paper.tex:
  (1) web family 325.2, positive representation with condition number 2;
  (2) the rectangular open-chain estimate with constant 2.
The existing even-order trace bound supplies the improved even constant.

The new conclusions have complete human-readable proofs relative to
these inputs. They have not been formalized in Lean. The bound concerns
the absolute value of the trace, not the trace norm of the remainder.
The measures need not be positive, unique, or absolutely continuous.
The constant 4 is not claimed to be optimal. The literature comparison
is targeted; priority beyond the inspected repository is not certified.

FILES

paper.tex / paper.pdf           Main paper.
code/verify_exact.py            Exact SymPy verification of identities.
verification/exact_checks.json  Recorded results of 62 exact test cases,
                               plus the third-order lower-bound example.
verification/proof_review.txt  Mathematical review checklist and limits.
sources/manifest.json           Pinned source paths, URLs, hashes, sizes.
requirements.txt               Verification dependency.
Makefile                       Standard local build and verification.

REPRODUCE

With an ordinary TeX installation and SymPy:
  make paper
  make verify

Or:
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  python3 code/verify_exact.py

The checks use exact integer and rational arithmetic. They test index
order, factorials, and the boundary-pole cancellation. They do not prove
the universal analytic estimates or audit the accepted source theorems.
