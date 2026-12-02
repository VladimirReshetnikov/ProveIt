RESEARCH EXTENSIONS OF THE PROVEIT THEOREM COLLECTION
Prepared for Vladimir Reshetnikov — December 1, 2026

CONTENTS

1. probability/joint_density_moments.pdf and .tex
   Joint density energies under a shared random environment
   Exact moment domains, Pareto products, and arithmetic collisions
   The complete proof is in the accompanying proofs.tex.

2. arithmetic/cubic_rank_fluctuations.pdf and .tex
   Cubic elliptic-rank fluctuations and Brownian field flags
   Exact cubic marginal distributions and a functional limit theorem.

Both papers are complete mathematical manuscripts. Figures are supplied as
vector PDF and PNG. The code, recorded verification outputs, source provenance,
and independent AI proof reviews are included. The reviews are not external
peer review or a proof-assistant formalization.

MAIN RESULTS

The first paper considers random digit measures sharing independent uniform
stick-breaking factors. If h_i > 1 is the collision entropy of digit law i,
and Z_i is its squared L2 density norm, then for q_i >= 0:

  E product_i Z_i^(q_i) is finite if and only if
  sum_{i in J} q_i < 1 - exp(-sum_{i in J} h_i q_i)

for every nonempty subset of the positive-exponent coordinates. Every equality
boundary diverges. After arranging h_i increasingly, only the ordered prefixes
need be tested. The proof also establishes existence of the densities.

For a weighted product, the exact tail exponent is the minimum of explicit
prefix thresholds. Every possible controlling prefix can occur. A full Pareto
asymptotic, with an explicit positive constant, is proved when the full prefix
is uniquely controlling. The concrete three-law example with uniform digit
counts 4, 4, 64 and weights 3/10, 3/10, 2/5 has exact exponent 5/6, determined
by the first pair. All scalar tests and the full-set test are strictly
admissible at that critical point.

Using the accepted prime-predecessor Poisson–Dirichlet input, these results
classify joint collision moments for products of divisors of the same p-1.
The prime-bound limit is taken first and the small-radius limit second.

The second paper uses the accepted realization of rank patterns Q+ABC in
totally real multiquadratic extensions. For nonsingular Q and independent
A, B, C, random middle-dimensional subfields have two explicit parity-dependent
limiting rank-deficit laws. They have the same moments of every order but
different zero masses and disjoint nonzero supports. Their first four even
moments are 1, 3, 15, 1845/16. The quadratic predecessor's eighth moment is 135.

Along the entire random field flag, the cumulative normalized rank deficits
converge to Brownian motion with variance 3+2*sqrt(2). The underlying finite-field
invariance principle holds for every fixed Boolean function of finitely many
linear forms added to a nonsingular quadratic. It also holds for varying cores
with b_r linear marks and Fourier coefficient l1 norm M_r whenever

  M_r * (b_r + log r) / sqrt(r) tends to zero.

In particular, it holds for arbitrary cores using at most
(1-epsilon)*log_2(r) marks, and for monomial cores using o(sqrt(r)) marks.
Arithmetic realization is used only for the permitted cubic patterns.

ASSUMPTIONS AND PROVENANCE

Repository: https://github.com/VladimirReshetnikov/ProveIt
Pinned commit: 2df1f4df10406ce14a833d94e6b42984e5020495

The inspected inventory includes docs/theorems/packages and docs/theorems/web.
SOURCE_MANIFEST.json gives the exact principal paths, Git blob hashes, URLs,
and roles. In particular, the web inputs include the prime-predecessor
Poisson–Dirichlet theorem, Goldfeld density, and low-Selmer-corank full BSD.
The papers accept the specified source theorems as requested. Their new
finite-field and probabilistic arguments are proved independently of those
arithmetic assumptions. Classical inputs are explicitly cited.

Novelty claims concern the extensions relative to the inspected collection.
No worldwide priority certification or solution of a named open problem is
claimed. The papers state the boundaries of what is proved: in particular no
full Pareto constant in every proper-prefix phase, no simultaneous prime/radius
limit, and no rank distribution for arbitrary elliptic curves.

REPRODUCING THE ARTIFACTS

Requirements: Python 3.12 or later with the packages in requirements.txt, and
a conventional TeX Live or MiKTeX installation containing pdflatex, AMS math,
Latin Modern, geometry, microtype, hyperref, bookmark, enumitem, fancyhdr,
graphicx, booktabs, mathtools, array, and xcolor.

From this directory:

  python3 -m pip install -r requirements.txt
  python3 reproduce.py

To run the checks and regenerate the figures without TeX:

  python3 reproduce.py --checks-only

To compile the supplied sources and figures without rerunning checks:

  python3 reproduce.py --pdfs-only

The script works relative to its own location. Build logs and auxiliary TeX
files go into build/. The final PDFs are copied to their paper directories.
reproduction_report.json records the executed commands and their status.
The source SHA256SUMS.txt describes the original delivered bundle; regenerating
PDFs, figures, timing values, or environment records may change their hashes.

VERIFICATION SCOPE

Arithmetic: exhaustive exact signed Walsh histograms for all 2,131,008
zero-constant quadratics in dimensions 3 through 6, compared with the exact
finite-mixture formula; rational finite moments; symbolic limiting moments;
high-precision evaluations of the limiting series. The high-precision
evaluations are numerical diagnostics, not certified interval bounds.
Small-dimensional cubic coset weight distributions have classical predecessors;
these computations verify this manuscript's formulas, not a novelty claim for
the finite data. The arithmetic paper cites the relevant coding-theory sources.

Probability: exact rational finite-density identities, eight Wasserstein
coupling checks, all seven subset comparisons in the worked boundary example,
and two exact autocorrelation-mass checks. Conditional-overlap quadrature,
1,800 random prefix comparisons, scalar roots, and plotted curves are labeled
numerical diagnostics. They support the algebra and illustrations; the
infinite-dimensional and asymptotic results rely on the written proofs.

All pages of both final PDFs were rendered and visually inspected.

