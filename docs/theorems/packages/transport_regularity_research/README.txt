A SHARP TEMPORAL REGULARITY THRESHOLD FOR NEAR-OPTIMAL TRANSPORT
Research archive prepared for Vladimir Reshetnikov
December 1, 2026

START HERE
----------
Read transport_regularity.pdf. The complete editable paper is
transport_regularity.tex. SOURCE_MANIFEST.json records the inspected repository
snapshots and primary literature. No upstream paper has been copied into this
archive.

MAIN THEOREM
------------
Fix dimension d >= 2 and the probability-uniform source rho on [-1,1]^d.
The paper constructs X in C^1([0,1]; L^2(rho; R^d)) whose target laws mu_t:
  * have barycenter zero and at most two atoms in the same fixed cube;
  * start and end at the point mass at zero;
  * form a 3/4-Lipschitz curve in quadratic Wasserstein distance.

The sampler has sup_t ||X'_t||_2 <= 3/4 and squared kinetic action below 1/6.
Nevertheless, the unique quadratic optimal maps T_t from rho to mu_t have
finite cubic variation and infinite p-variation for every 0 < p < 3.
This obstruction survives increasing homeomorphic changes of time.

For every finite r >= 1, the exact optimal-map path belongs to W^{s,r} in time
when 0 < s < 1/3, and fails to belong when 1/3 < s < 1. The paper makes no
assertion at the critical Sobolev exponent s = 1/3.

An exact accuracy frontier makes the result robust. A nonnegative C^1
envelope eta(t) is part of the construction. Every sampler Z_t having the
same target laws and excess cost at most kappa*eta(t), with fixed
0 <= kappa < 1/24, has infinite p-variation for all p < 3.
If Z is strongly measurable, it also fails all W^{s,r} spaces with
1/3 < s < 1 and finite r >= 1. At kappa = 1/24, the C^1 sampler X itself
meets the bound. This constant is specific to the stated normalization and
example; it is not claimed to govern arbitrary transport problems.

The accepted repository theorem gives the general transfer inequality
V_{3q}(T_mu) <= C^{3q} V_q(mu), q >= 1. The paper constructs sharp examples
for every q. Its explicit cubic example also admits a direct finite-cubic
variation proof.

NORMALIZATION AND PARAMETERS
----------------------------
Cost is the full squared Euclidean cost:
  C(Z) = integral |x-Z(x)|^2 d rho(x).
Excess cost subtracts W_2(rho,mu)^2. Using half-squared cost halves all
excess-cost constants, including the critical value 1/24.

V_p is unrooted p-variation: the supremum of sums of pth powers of increments.
All differentiability and map-distance statements use the common space
L^2(rho; R^d), not a pointwise velocity bound.

The final schedule is:
  a_j   = 2^(-2*j^2-4)
  N_j   = 2^(3*j^2-2*j)
  h_j   = 2^j * sqrt(a_j)
  ell_j = 2^j * a_j^(3/2)
Each level uses two radial bridges and N_j full tilt cycles, parameterized
with sigma(u)=3*u^2-2*u^3. Its duration is 2*h_j+2*N_j*ell_j.
The total active duration is at most 67/96. The action is below
93/560 < 1/6. The sampler is zero after the active interval.
The fixed source cell throughout a level is H_(a_j/2).
On radial pieces eta(t)=r(t)*a_j^2; on tilt pieces eta(t)=a_j^2.
The radial factor is r, not r^2.

EXACT CHECKS
------------
Run:
  python3 code/verify_geometry.py > verification/exact_checks.json

This standard-library program uses exact rational polygon clipping, areas,
first moments, the four assignment regions, and the two-by-two transport
coupling interval. The supplied successful run contains 124 block instances
and 51 clipped-frontier instances. It also records the final schedule and
finite action sums. These are independent finite checks of displayed
identities. They do not prove the infinite-path statements, optimality
against all measurable competitors, or historical novelty; those questions
are addressed by the proofs and literature discussion.

BUILD THE PAPER
---------------
The compiled PDF and vector figures are supplied. To rebuild using an
existing TeX installation:
  bash build.sh
To run the exact checker before the two pdflatex passes:
  bash build.sh --verify
To regenerate figures as well:
  bash build.sh --verify --figures

The build script performs no network downloads or package installations.
A normal TeX Live installation with the packages listed in the manuscript
preamble is sufficient. Figure generation additionally uses NumPy and
Matplotlib; requirements.txt records the tested versions and is for figures
only. The exact checker does not need those packages.
PDF and SVG figures are vector exports; PNGs are inspection previews.

STATUS AND ATTRIBUTION
----------------------
The complete human-readable argument is in the paper. The uniform
one-third stability input is OpenAI family 374, accepted as requested.
The other two requested repositories were inspected but are not hypotheses
of the selected proof. The source's reported Lean formalization is distinct
from verification of this manuscript.

The new results have not been formalized or kernel-checked in Lean.
formalization_plan.txt is a plan, not a formal proof or a claim of compilation.
The proposal concerns the exact dynamic and accuracy statements. The targeted
literature review does not certify publication priority, historical novelty,
or the description "major breakthrough." Static instability and earlier
time-regularity work are explicitly credited.

No claim is made for uniformly regular positive target densities, for the
critical Sobolev line, or for a universal accuracy threshold beyond this
normalized family. Late-level pulse counts are enormous; the archive
verifies formulas without claiming an efficient full simulation.

