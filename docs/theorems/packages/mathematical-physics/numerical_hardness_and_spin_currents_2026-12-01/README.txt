TWO PROVED EXTENSIONS OF RECENT REPOSITORY THEOREMS
Prepared for Vladimir Reshetnikov | 1 December 2026

CONTENTS

1. robust_arithmetic_lower_bounds.pdf and .tex
   Border Hardness Forces Numerical Anti-Concentration
   Main research paper: a transfer from border arithmetic circuit hardness
   to uniform numerical approximation bounds for adaptive randomized real
   arithmetic programs, including comparisons and division.

2. nonabelian_spin_current.pdf and .tex
   Sharp kinetic energy with matrix currents
   Companion paper: a sharp one-dimensional matrix density-current kinetic
   inequality, exact elimination of the prescribed current, and complete
   equality classification within the stated regularity class.

3. verify_rational_jets.py and rational_jet_results.json
   Reproducible exact checks of rational clearing and target-degree jets,
   including high-degree denominators and degenerating parameter families.

4. verification_spin_current.py and verification_spin_current.json
   Twenty-four exact symbolic checks of matrix algebra, gauge signs,
   constants, elementary integrals and the noncommuting equality example.

5. prior_art_audit.txt and spin_current_mathematical_audit.txt
   Independent AI mathematical review and bounded literature-search record.
   These are not reports of human peer review.

6. repository_sources.json
   Exact repository commits, theorem inputs and verification boundaries.

7. validation_report.txt, requirements.txt, Makefile, SHA256SUMS.txt
   Reproduction and integrity information.

WHAT WAS ESTABLISHED

For a polynomial F in N variables of degree at most d, if its complex
border circuit size exceeds 100(s+N+1)(d+1)^2, every randomized arithmetic
decision program of depth at most s satisfies

   Prob(|output - F(X)| <= epsilon)
       <= min(1, C(F,s,K) * epsilon^(1/(2^s+d)))

on uniform input in a fixed full-dimensional cube K. The constant is
independent of the algorithm, its constants and its random-seed law.
Using Anthropic's assumed border lower bound, this gives superpolynomial
precision-uniform operation lower bounds for the permanent and the
Hamiltonian cycle polynomial, even on matrices with entries in [1,2].
The paper also gives an expected-time tradeoff and an effective, generally
impractical way to obtain a precision threshold for rational data.

For a finite-energy fermionic one-particle state Gamma on L^2(R;C^m),
the companion proves

   T(Gamma) >= (pi^2/4) integral tr(R^3) + integral Q_R(J),

where R is the matrix density, J is the matrix current, and in an
eigenbasis of R,

   Q_R(J) = 2 sum_{lambda_i+lambda_j>0}
                 |J_ij|^2/(lambda_i+lambda_j).

Both coefficients are sharp. Singular matrix densities are allowed.
The exact constrained-search identity and equality classification have
the additional local regularity assumption stated in the paper.

ASSUMPTIONS, ORIGINALITY AND VERIFICATION

As requested, the claimed upstream repository results are accepted as
correct. Their complete upstream proof developments were not rebuilt.
Both additional arguments are supplied as human-readable mathematical
proofs, with independent AI checks. Neither paper is a complete Lean
formalization. Finite symbolic verification supplements the proofs and
does not certify their functional-analytic or compactness steps.

No exact prior match for the main combined theorem was found in the
bounded literature search. Several close predecessors are explicitly
cited. Historical priority and breakthrough significance have not been
established. These are proved candidate research contributions, not a
certified resolution of a named open problem.

The arithmetic result is about exact-real arithmetic with charged tests
and arithmetic operations. It does not give a useful numerical precision
bound, a constant-error permanent hardness result, or a Boolean/bit-model
complexity separation. Its effective threshold algorithm is a terminating
symbolic procedure, not an efficient implementation.

The spin-current note explicitly credits earlier non-Abelian gauge and
current-density work. Its new proposed combination uses the imported
sharp spectral theorem. Its exact current-elimination statement rotates
the matrix density; it does not silently keep that matrix density fixed.

REPOSITORIES REVIEWED

anthropics/formal-math
  487d55985d80f85f6b749248c513ec43eae38336
openai/math
  3344da59991ed94f9ba711217b29c1d760badfa6
AxiomMath/erh-totally-real
  c578e9b1b80b7d649bde82eb8f0ff02d176ae301

The AxiomMath results were reviewed for scope and possible applications.
They are not a dependency of either final theorem. The direct arithmetic
consequences examined there did not provide a stronger research candidate.

REPRODUCTION

Requirements: a working pdfLaTeX installation with the conventional LaTeX
packages listed in the sources; Python 3 with SymPy 1.14.0.

  python3 verify_rational_jets.py
  python3 verification_spin_current.py
  make papers

The Makefile runs pdfLaTeX three times for stable references and contents.
It disables shell escape. A normal full TeX Live installation suffices.
No external files or network access are needed to build the papers.

SHA256SUMS.txt records the delivered versions. Rebuilding PDFs with a
different TeX version can change their bytes without changing the content.
