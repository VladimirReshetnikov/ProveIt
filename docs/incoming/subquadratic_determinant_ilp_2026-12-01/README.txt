SUBQUADRATIC DETERMINANT DEPENDENCE IN INTEGER PROGRAMMING
An exact convolution transfer through short lattice quotients
Research manuscript prepared for Vladimir Reshetnikov, December 1, 2026

MAIN RESULT

For standard-form integer programming

    minimize c^T x subject to A x = b, x in Z_{>=0}^n,

let r = rank(A), L be the complete binary input length, and Delta_Lambda
be the largest index of a full-rank column sublattice in A Z^n. For a
full-row-rank matrix it equals the largest absolute maximal minor divided
by the gcd of all maximal minors.

An exact length-s min-plus convolution algorithm with exponent rho and
polynomial bit overhead yields an exact integer-programming algorithm in

    2^{O(r)} Delta_Lambda^rho poly(L),   1 <= rho <= 2.

The polynomial degree is independent of r. Deterministic and Las Vegas
expected-time guarantees transfer. Infeasibility, bounded optimization,
and unboundedness are covered, with exact solutions or improving rays.

Accepting the repository-associated real min-plus product theorem of
Alman and Vassilevska Williams (arXiv:2610.06783, Theorem 35), the concrete
corollary is an exact Las Vegas algorithm with expected bit complexity

    2^{O(r)} Delta_Lambda^{1.999} poly(L).

The new ingredient proposed here is a deterministic additive encoding of
ellipsoidal lattice states in a cyclic group of order <= 256^r Delta_Lambda.
It preserves the additions needed by the dynamic program, including pairs
whose sum would otherwise lie outside a retained parent state set.

PROOF AND NOVELTY STATUS

The complete argument is in subquadratic_determinant_ilp.pdf and its LaTeX
source. The transfer theorem is independent of the particular numerical
min-plus exponent. The 1.999 corollary accepts the source paper's theorem
under the research brief's premise and audits its integer bit complexity.

This manuscript is a proposed new research result, not a certified global
priority claim. A finite search found no identical uniform transfer. The
current 2026 literature already contains the quadratic determinant
algorithm, the Euclidean halving architecture, finite-group convolution,
and stronger exponents for different fixed-rank parameterizations. Those
are credited. The paper explains the joint role of uniform rank dependence,
intrinsic determinant, exactness, and absolute polynomial encoding factors.

The full proof is not formalized in Lean, and has not received external
peer review. The supplied prototype uses elementary convolution and does
not implement the asymptotically fast upstream min-plus primitive. No
practical performance claim is made.

CONTENTS

  subquadratic_determinant_ilp.pdf   Complete typeset research manuscript.
  subquadratic_determinant_ilp.tex   Editable source; bibliography included.
  AUDIT.txt                        Literature and proof audit, including
                                   the bit model and version-sensitive comparisons.
  FORMALIZATION_PLAN.txt           Precise module and theorem obligations;
                                   a plan, not an asserted formal proof.
  source_manifest.json             Pinned repository snapshots, source
                                   URLs, and source-file hashes.
  incoming_archive_manifest.json   Names and Git blob hashes of the 88
                                   incoming archives reviewed for overlap.
  requirements.txt                 Python validation dependency.
  build.sh                         Rebuild the PDF with a normal TeX setup.
  verify.sh                        Rerun all finite validation scripts.
  SHA256SUMS                       Integrity hashes for the packaged files.

  code/geometry_hash.py            Exact rational normalization, covariance
                                   ellipsoid, lattice enumeration, prime
                                   selection, and additive encoding.
  code/reference_solver.py         Reference halving DP and compressed
                                   witness recovery; see scope below.
  code/test_geometry.py            Geometry, normalization, collision, and
                                   transition checks.
  code/run_validation.py           DP versus exhaustive optimization,
                                   signed-cost, infeasibility, scaling,
                                   and huge-multiplicity checks.
  code/test_dense_reduction.py     Matrix-block convolution, cyclic folding,
                                   two sentinel layers, and witness tests.

  validation/geometry_results.json
  validation/results.json
  validation/dense_reduction_results.json
  validation/summary.txt           Recorded successful validation scope.
  validation/pdf_quality.json      Compilation and rendered-layout checks.

REPRODUCING THE FINITE CHECKS

Tested with Python 3.12.14 and SymPy 1.14.0. From this directory:

    python3 -m pip install -r requirements.txt
    bash verify.sh

Individual commands are:

    python3 code/test_geometry.py
    python3 code/run_validation.py
    python3 code/test_dense_reduction.py

The scripts use exact integers and rationals. Random test cases use the
fixed seed 20261201; all checks themselves are exact. Timings in the JSON
files vary by machine and are incidental, not asymptotic evidence.

REFERENCE SOLVER SCOPE AND OBJECTIVE CONVENTION

The manuscript minimizes c^T x. The reference function solve_finite_ilp
maximizes its supplied objective. To test a minimization instance, pass
-c; negate the returned objective. The returned vector then minimizes c.

Except for explicit trivial cases, the reference solver requires a finite
maximum as a caller promise. It does not implement a general rational LP
oracle or general improving-ray extraction. Those polynomial-time steps
are specified in the mathematical algorithm. Do not treat the prototype
as a production solver for arbitrary unbounded instances.

The local-hash transitions and dense-blocking routines are checked
separately. The reference DP uses elementary convolution. These choices
make the finite checks transparent; they are not an implementation of the
full fast composition. A real implementation of the claimed asymptotic
algorithm would replace that convolution with the accepted fast primitive
and add standard LP preprocessing.

BUILDING THE PDF

Use a complete LaTeX installation with pdflatex and the packages listed
in the source (including Latin Modern, AMS packages, hyperref, microtype,
geometry, and fancyhdr):

    bash build.sh

The script uses latexmk if available, otherwise three pdflatex passes,
otherwise Tectonic. No BibTeX step is required. Build products are kept in
build/ and the finished PDF is copied to the top-level directory.

Checksums can be verified before rebuilding or rerunning validation:

    sha256sum -c SHA256SUMS

REPOSITORY DEPENDENCIES

The numerical speedup comes from the paper associated with
anthropics/formal-math/3sum-apsp. The geometric motivation comes from
ProveIt's ai_math_research.zip, which in turn cites OpenAI result family
097. The final proof uses an elementary terminal signing lemma and the
classical Steinitz lemma; it does not need the stronger new prefix theorem.
No result from erh-totally-real is needed for this construction. All four
requested repositories were considered; their roles are not interchangeable.

External papers and repositories are cited, not redistributed wholesale.
For exact source versions and the limits of the novelty audit, consult
the manuscript, AUDIT.txt, and source_manifest.json.
