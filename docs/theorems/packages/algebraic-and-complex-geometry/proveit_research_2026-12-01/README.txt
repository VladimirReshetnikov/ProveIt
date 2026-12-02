THREE MATHEMATICAL EXTENSIONS OF PROVEIT
Research date: December 1, 2026

Start with research_results.pdf for the complete bookmarked volume, or with
overview/research_overview.pdf for a five-section guide. The three papers are
independently readable and all their LaTeX sources are included.

1. WHAT WAS PROVED

ARITHMETIC: arithmetic/chow_generation.tex and .pdf

For an abelian variety A over a finite field, define c(A/k) as the least
codimension needed to generate CH*(A^n)_Q for EVERY n. A finite semigroup of
Frobenius eigenvalue relations determines this invariant exactly. Positive
Hilbert-basis atoms give upper bounds by factorization and lower bounds by
the quotient of the positive-degree ideal by its square.

The geometric invariant satisfies the determinant-sensitive bound
  c_geom(A) <= B_delta Delta <= K^delta delta^(delta/2) m^delta,
where delta is slope-matrix rank, m is the Newton-slope denominator, and
Delta is the maximal intrinsic column-lattice index. K is the symbolic
absolute constant inherited from the supplied Euclidean Steinitz theorem.
No unsupported numerical value of that constant is substituted.

A finite cyclic phase group gives an EXACT simultaneous descent period tau.
Over an extension of degree k,
  c(A/F_(q^k)) <= [tau/gcd(tau,k)] c_geom(A).
This is sharp: for every odd M >= 3 and prime p == -1 modulo M there is a
simple supersingular A_M/F_(p^2) with
  dim A_M = phi(M)/2,
  c(A_M/F_(p^(2k))) = M/gcd(M,k),
  c_geom(A_M) = 1, and tau(A_M) = M.
Thus c(A/k)/dim A is unbounded. The claim concerns all powers, not cycles
whose codimension exceeds the dimension of their ambient variety.

An explicit example E: y^2=x^3+(1+2u), over F_5[u]/(u^2-2), has 31 points.
On E^6 the rational codimension-three Chow group has dimension 402, but
divisor products span only 400. Every power becomes divisor-generated after
a cubic field extension. Complete exact point and semigroup checks are included.

TENSORS: tensor/critical_faces.tex and .pdf

For every fixed finite positive-integer-weighted direct sum of graph tensors,
the largest exactly extractable wire dimension between two fixed terminals is
  Q_n = C_(n mod h) B^n n^(-r/2) (1+o(1)).
The exponent r is the dimension of the smallest face of the active-cut
polytope containing the entropy-gradient vector. The constants are explicit
Gaussian-cone probabilities times convergent lattice sums. This handles
degenerate critical points where merely counting active cuts is incorrect.

The normalized limit always exists and lies in [0,1/2] union {1}. Hence a
limiting normalized extraction fraction strictly between one half and one
is impossible in this class. Every full-dimensional rational polyhedral
cone in a count-vector tangent space can occur as a critical Gaussian cone.
The paper also proves joint lattice/Gaussian output statistics and an exact
weighted three-edge phase diagram, including distinct periodic constants.

Here Q_n is an algebraic output dimension, not a success probability. The
target is a single wire between specified terminals; no claim of a full
classification of arbitrary multipartite tensor conversion is made.

CURRENTS: currents/matrix_current_continuum.tex and .pdf

For positive-definite constant matrix density R and arbitrary Hermitian
constant currents, let F denote the discrete torus kinetic constrained
minimum and H the continuous-momentum minimum. With N=tr R,
  H - dN/12 <= F <= H + dN/4.
The error is uniform in matrix dimension, current size, anisotropy and
noncommutation. The upper coefficient is sharp in every dimension; the
lower universal coefficient is sharp already in dimension one.

Both problems have attained matrix duals; the continuum optimizer is a
unique compactly supported spectral projector almost everywhere. Isotropic
Clifford currents admit an exact signed-radius formula, with a transition
whose nonlinear energy term is proportional to |r-r_c|^(1+1/d). The energy
is C^1 but not C^2 in every d>=2. The comparison theorem quantifies how the
torus approaches this law, including shrinking current windows.

2. ASSUMPTIONS, PREVIOUS WORK, AND STATUS

The user's premise that the supplied claimed results are correct is followed.
The arithmetic paper labels two imported research inputs:
  C: the supplied Chow--Tate identification over finite fields;
  G: the supplied determinant bound for Graver elements, using Steinitz.
Its finite-semigroup and cohomological statements use classical theory;
Input C transfers them to rational equivalence, and G gives the improved
quantitative determinant bound. The exact algorithms need no numerical
Steinitz constant. They compute spectral degree certificates, not equations
for efficient algebraic-cycle representatives.

The tensor and current results are proved without the stronger upstream
spectral-price or sharp matrix Lieb--Thirring claims. The tensor paper credits
the repository's exact graph-mixture formula and symmetric-tree prefactor.
The current paper credits the familiar Rashba annulus geometry. Arithmetic
prior work includes Zarhin's existence and finite-detection results (with
the 2025 correction) and the signed-relation bounds of Dupuy, Kedlaya and
Zureick-Brown. Those earlier conclusions are not presented as new.

The catalog comparison and targeted primary-literature search identify the
specific extensions; they cannot certify worldwide publication priority.
These are written mathematical proofs, reviewed internally by independent
research agents, not external peer review or Lean/Rocq formalizations.

3. DIRECTORY CONTENTS

  research_results.pdf              Combined bookmarked volume.
  overview/research_overview.tex     Overview source and compiled PDF.
  arithmetic/                       Arithmetic paper, exact checker, results.
  tensor/                           Tensor paper, checks, PDF/PNG figure.
  currents/                         Current paper, checks, PDF/PNG figure.
  provenance/sources.json            Pinned URLs, hashes, dependence roles.
  provenance/environment.json        Versions used for the delivered checks.
  review/                           Internal proof and scope review notes.
  build.py                          Portable verification/build/merge driver.
  requirements.txt                  Python package requirements.
  SHA256SUMS.txt                     Integrity hashes for delivered files.

All needed proof text is in the archive. The full third-party source
collection is not redistributed; pinned URLs and source hashes are provided.
The source revision is 2df1f4df10406ce14a833d94e6b42984e5020495.
The inspected web catalog refers to upstream OpenAI revision
3344da59991ed94f9ba711217b29c1d760badfa6.

4. REPRODUCTION

Python 3.10 or later is recommended. The arithmetic checker uses only the
standard library. The other scripts need NumPy, SciPy, SymPy, mpmath and
Matplotlib. Merging the volume requires pypdf.

From this directory:
  python3 -m pip install -r requirements.txt
  python3 build.py --verify
  python3 build.py --build

The verification command reruns all supplied checks and regenerates the
tensor and current figures. --quick shortens only the tensor large-n grid:
  python3 build.py --verify --quick
It overwrites tensor/checks/verification.json and the corresponding figure
with that shorter run. The delivered files record the FULL run.

Building requires a functioning standard TeX Live installation containing
the packages named in the TeX preambles. The driver prefers latexmk and
otherwise runs pdflatex three times. To merge already compiled component
PDFs without invoking TeX:
  python3 build.py --merge-only

Direct check commands, run inside the named directory:
  arithmetic: python3 verify_semigroups.py
  tensor:     python3 code/verify_critical_faces.py
  currents:   python3 verification/verify_currents.py
              python3 verification/make_figure.py

Numerical results may vary in their last digits by platform. Exact finite
checks use integers, rational arithmetic, symbolic identities, or finite
fields. Floating-point LP and convergence diagnostics are labeled as such
and are not substituted for proofs.

5. RECORDED VALIDATION

Arithmetic: ten exhaustive small phase-semigroup cases; explicit 31-point
curve count; E^6 rank table; all cyclotomic example-table arithmetic.
Tensor: 95 exact finite comparisons; all five regimes through n=2592;
all residues through n=2594 at q=512; exact rational lattice coefficients;
analytic bound 1.073e-12 on the truncated positive series tail.
Currents: 124 exact rational tent cases; 14 symbolic derivative cases;
eight high-precision dimension/side cusp checks; 25 numerical LP comparisons
with recorded moment residuals, dual gaps, and support checks.

All component PDFs were compiled, rendered, and visually inspected.
Independent proof-review reports are included. SHA256SUMS.txt verifies the
delivered version; rebuilding will naturally change some recorded hashes.
