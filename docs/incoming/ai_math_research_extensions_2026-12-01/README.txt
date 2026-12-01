RESEARCH EXTENSIONS FROM THE RECENT AI-ASSISTED MATHEMATICS REPOSITORIES
=====================================================================
Prepared on December 1, 2026.

This archive contains two research manuscripts, their complete LaTeX sources,
compiled PDFs, exact computational checks, an arithmetic-circuit compiler,
and source provenance. Start with geometry/near_round_undecidability.pdf.

1. RATIONAL-POINT UNIVERSALITY ON NEARLY ROUND ALGEBRAIC SPHERES
-------------------------------------------------------------
geometry/near_round_undecidability.tex and .pdf

An effective construction converts any integer polynomial equation f=0 into
one degree-eight equation H=0. Its entire real zero set is a compact,
real-analytic, positively curved sphere bounding a strictly convex body.
The radial function can be made arbitrarily close to 1 in any specified
finite C^k norm. One rational point N is supplied, and there is an explicit
bijection:

  (H=0)(Q) minus {N}  <-->  (f=0)(Q) x Q.

The equation is H=2*M^2*(R^4-1)-P^2, where R is the squared Euclidean norm
and P is an explicitly constructed quartic. For prescribed C^2 error and
curvature tolerance epsilon, M=ceil(100*C*d/epsilon) suffices, where C is
the maximum of 1 and the coefficient l1 norm of P, and d is the dimension.

The construction and its geometric proof are unconditional. Accepting
OpenAI family 004, rational-point uniqueness, existence of another point,
and finiteness are undecidable on this constructed class. Accepting that
source's stronger Section 7 statement gives Turing degree 0 prime.

Scope: ambient dimension varies; real nonsingularity does not imply
complex or projective smoothness. The degree is exactly eight for the
displayed polynomial. An optional factorization gives an absolutely
irreducible defining polynomial of degree at most eight. The manuscript
does not assert a fixed-dimensional undecidability theorem or many-one
completeness for the halting problem.

2. QUANTUM CIRCUIT LOWER BOUNDS
------------------------------
quantum/quantum_lower_bounds.tex and .pdf

Accepting the clause-sensitive exact #3SAT algorithm in Anthropic's eth
development, one language F in E^NP has the following property. For every
fixed finite bounded-arity unitary gate set G with algebraic entries, some
c_G>0 gives, at infinitely many input lengths N:

  QSize_G^(2^(-N))(F_N) > c_G * N * sqrt(log_2 N).

The same F works for every such G. In particular this holds for exact
quantum circuits. Depth and connectivity are unrestricted, all gates are
counted, workspace starts in zero, and output garbage is permitted.

The proof includes a linear-size signed-count reduction for exact algebraic
probabilities, a rounding gap sound against arbitrary guessed quantum
circuits, and a locally addressable accepting-tableau construction.

Scope: this is not a constant-error quantum circuit lower bound, not an
almost-everywhere lower bound, and not a result allowing arbitrary advice
states or a continuously parametrized gate alphabet. E^NP is exponential
deterministic time with an NP oracle.

CONTENTS
--------
geometry/near_round_undecidability.{tex,pdf}  Complete geometric manuscript
geometry/code/convex_sphere.py               Exact arithmetic-circuit compiler
geometry/code/example_circuit.json          Input encoding x^2-2=0
geometry/example_compiled.json              Compiled formula and certificates
geometry/code/verify_exact.py               Exact symbolic checks
geometry/verification_results.json          Recorded results
geometry/code/make_figure.py                Reproducible scientific figure
geometry/figures/                           Figure in PDF, PNG and SVG
quantum/quantum_lower_bounds.{tex,pdf}        Complete quantum manuscript
quantum/code/verify_quantum_reductions.py    Exact finite-circuit checks
quantum/code/verification_results.json      Recorded results
provenance/accepted_inputs.json              Pinned upstream statements/hashes
provenance/literature_and_review.txt         Attribution and review boundaries
provenance/verification_summary.json         Final build/check record
run_checks.py                               Runs both exact verifiers
requirements.txt                            Reproduction dependencies
SHA256SUMS.txt                              Checksums for archived deliverables

REPRODUCING THE COMPUTATIONAL CHECKS
----------------------------------
The supplied dependency versions were tested with Python 3.12. The quantum
verifier uses only the standard library. The geometric verifier additionally
requires SymPy. These two verifiers use Python 3.10-compatible syntax; the
optional pinned plotting dependencies require Python 3.11 or newer.
From the archive root, run:

  python3 run_checks.py

For the supplied arithmetic circuit:

  python3 geometry/code/convex_sphere.py geometry/code/example_circuit.json --output geometry/example_compiled.json

The compiler accepts JSON containing named input variables, integer constants,
and add/sub/mul/const gates. It does not execute input strings or solve the
source rational equation. The Python API also accepts quadratic residuals.
Only the C^2 and curvature scale is implemented in the compiler; the higher
C^k statement is proved by effective derivative recursion in the manuscript.

To regenerate the figure, install the other packages in requirements.txt and
run:

  python3 geometry/code/make_figure.py

BUILDING THE PDFS
-----------------
Use the supplied build_pdfs.py helper, or a standard LaTeX distribution.
From the archive root, the helper command is:

  python3 build_pdfs.py

The manuscripts use standard article, AMS math, Latin Modern, microtype,
geometry, hyperref and related packages; no BibTeX run is needed.
From each manuscript's directory, run pdflatex on its .tex file twice (or
use latexmk -pdf). The helper documents the fallback used for the supplied
PDFs in an environment whose standard format search path was incomplete.

WHAT WAS AND WAS NOT VERIFIED
-----------------------------
Both manuscripts contain complete human-readable proofs of the new
reductions. The arguments received separate AI mathematical review and
adversarial checks. The geometry verifier checks exact polynomial identities,
generated coefficients, explicit examples and rational bounds. The quantum
verifier compares exact state-vector and path-pair computations and checks
the rounding and independent-query identities on finite examples.

These checks are not a full formalization of either theorem. No new Lean
proof is claimed or included. The repository theorems are accepted as the
user instructed; their proof builds were not rerun. The scripts do not
implement the upstream subexponential #SAT algorithm and do not test the
undecidability theorem by experiment.

NOVELTY AND ATTRIBUTION
----------------------
The archive offers explicit theorem statements with proofs, not a guarantee
of priority. The literature search did not locate the particular degree-eight
convex-sphere universality theorem or the stated quantum lower bound.
Earlier smooth-projective rational-point transfers, classical circuit lower
bounds and sparse quantum simulation are cited and are not claimed as new.
Expert assessment of historical novelty and significance remains necessary.

All three repositories in the request were inspected. The geometric theorem's
computability corollaries use OpenAI family 004; the quantum theorem uses the
Anthropic counting result. No AxiomMath theorem is needed in these two proofs.
The exact accepted inputs and inspected commits appear in the provenance
manifest. The manuscripts and accompanying implementation were generated
with AI assistance for this research request; they are not published or
independently human-refereed papers.
