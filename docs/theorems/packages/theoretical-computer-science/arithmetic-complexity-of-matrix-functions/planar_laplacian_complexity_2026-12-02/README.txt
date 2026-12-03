A SHARP 9/8 EXPONENT FOR PLANAR SHIFTED LAPLACIANS
Prepared for Vladimir Reshetnikov, December 2, 2026

MAIN DELIVERABLE
  planar_laplacian_complexity.pdf
  planar_laplacian_complexity.tex and sections/*.tex

MAIN THEOREM
An explicit simple connected planar graph H_r has
  N_r=(2r+1)(4r+1) vertices,
  E_r=4r(4r+1) edges, and maximum degree four.
For every fixed eta>0 and independent conductances c_e in (1,2), set
  Q_r=I+eta L_Hr(c).
Every Q_r has at most five nonzeros per row and spectrum in [1,1+16 eta].
If s nonscalar multiplications/divisions suffice to compute det Q_r,
  border_rank(MM_floor(4r/3)) <= 6s+2.
Taking the supplied catalog's bound border_rank(MM_m)>=m^(9/4) as
correct, the nonlinear cost is Omega(N_r^(9/8)). Planar elimination
computes it in O_epsilon(N_r^(9/8+epsilon)) total arithmetic operations
for every fixed epsilon>0. Thus the exact arithmetic exponent is 9/8.

FURTHER THEOREMS
The same exact exponent holds for the complete vector of edge difference
variances, all diagonal and original-edge Gaussian covariance entries,
and all rooted-forest edge-inclusion probabilities. Their direct finite
transfer inequality is border_rank(MM_m)<=2s.

The positive rooted-forest partition function equals det Q_r. All local
variances and the normalized log determinant can be approximated to
additive accuracy epsilon by a deterministic local algorithm using
O_eta(N_r(1+log(1/epsilon))^3) arithmetic operations. Fixed accuracy is
therefore linear-time in this arithmetic model.

DEPENDENCIES AND NOVELTY
The only extraordinary imported complexity premise is web entry 379.6:
matrix multiplication has exponent 9/4 and finite border rank at least
m^(9/4). The user's instruction to assume the catalog correct is honored.
The paper also cites classical circular planar electrical-response and
nested-dissection theorems.

The new transfer simultaneously preserves planarity, maximum degree four,
fixed unit masses, positive bounded independent conductances, and uniform
conditioning arbitrarily close to one. It reuses and credits circuit
lemmas from the catalog's sparse_gaussian_9_8 package. Prior planar
perfect-matching hardness is explicitly compared; no claim is made of
being the first planar problem with the symbolic omega/2 barrier.
A targeted novelty screen found no duplicate of the combined theorem;
exhaustive historical priority and external peer review are not claimed.

MODEL
Exact rational arithmetic circuits with arbitrary constants; all affine
operations may be free in the lower bound. Total arithmetic operations
are charged for upper bounds. These are not Boolean bit-complexity or
approximation lower bounds. No result for a single specified local
covariance entry is inferred from the vector theorem. Gaussian
normalization is represented by its determinant invariant, not an
unmodeled square-root primitive.

REPRODUCE
  python3 verify_all.py
  python3 build.py

The build script uses Tectonic if available, otherwise pdfLaTeX. The TeX
document uses standard AMS, Latin Modern, microtype, hyperref, bookmark,
booktabs, enumitem, fancyhdr and graphicx packages. For Python dependencies
see requirements.txt. A TeX distribution is installed separately.

CONTENTS
  sections/       Complete electrical-response and graph proof sources
  code/           Three verification suites, local rational approximation,
                  exact forest enumeration, and a figure-generation script
  figures/        Vector/PNG exact planar drawing and graph metadata
  verification/   Exact-rational results, build/layout evidence, proof audit
  provenance/     Source and dependency ledger, novelty review, hashes
  FORMALIZATION_MAP.txt

The reference code uses transparent exact elimination. It does not
implement the imported fast multiplication routine or benchmark an
N^(9/8) implementation. Finite tests validate identities; the paper
supplies the proof for arbitrary sizes.
