# Proof review and verification record

Date: December 2, 2026.

The review below was performed within the AI-assisted research process.
It is not external peer review or a proof-assistant certificate. The user
requested that the catalog's claims be accepted as true; those claims were
treated as explicit premises, not retested or silently promoted to new proofs.

## Paper I: exact asymptotic rank and convolution exponents

### Mathematical obligations checked

1. **Group law and presentation.** Bilinearity gives associativity; alternation
   gives the inverse and exponent-three assertions. The chosen commutator
   convention gives exactly B(v,w). Full row rank and nonzero columns yield
   center = derived subgroup. Graph incidence columns have at most two
   nonzero entries, explaining the sparse basic commutators.
2. **Central-character multiplicities.** The central idempotent summands have
   dimension p^d. A rank-r alternating form gives p^(d-r) copies of
   M_(p^(r/2))(C). Explicit Weyl matrices check the twisting sign. Each central
   character contributes dimension p^d, so total dimension is p^(d+k).
3. **Exact integer moment.** Four symplectic pairs per code column give rank
   8*weight(lambda A). The accepted 9/4 block moment therefore contributes
   3^(8m+weight), with no fractional exponent remaining.
4. **Input and output sizes.** The input explicitly lists k*m ternary entries,
   with k,m >= 1. The answer is bounded by 3^(9m+k). All repetitions used in
   the reductions create polynomial-size matrices and polynomial-length
   binary integer outputs. An expanded multiplication table is not the input.
5. **Counting class.** Guessing lambda and accepting 3^(8m+weight) branches
   gives #P membership. Rooted graph colorings supply the coefficient
   identity. Single-query digit recovery is a metric reduction from #3Col;
   the final completeness claim is conservatively stated under polynomial
   Turing reductions.
6. **Elementary approximation.** Repetition k+2 gives yes rank >= T and no
   rank <= T/9. Rational thresholds separate factor-two estimates and the
   inverse-polynomial exponent estimates.
7. **Constant-error strengthening.** The primary AOTW theorem was checked,
   including its rational-weight CSP convention. Rounding with B=68t produces
   at most 69t edges and soundness at most 33/34; positive-loop instances map
   to K4. Fixed repetition 68 gives a normalized exponent gap >= 1/545.
   Absolute error 1/2000 is separated by the rational threshold
   tau-1/1090. The rank estimate comparison uses Q^1090 and an integer power
   of three; no logarithm oracle or floating-point decision is assumed.
8. **Arithmetic interpretation.** Bilinear extraction bounds rank by twice
   circuit size. Fixed-block recursion, including the linear-combination
   cost and arbitrary remainder blocks, gives the matching upper exponent.
   This is nonuniform formal complex arithmetic, with a fixed group and
   increasing direct-power index, not a numerical bit-operation claim.

An independent AI review of the final manuscript, including the constant-gap
extension, found no mathematical blocker.

### Exact finite checks

`verify_group_rank.py` uses only exact integer, rational, and F_3 operations.
Its output is `group_checks.json` with a fixed pseudorandom seed for the
sampled matrix and group trials. The graph portion is exhaustive for all
simple labeled graphs with one through five vertices.

The checks compare independently formed alternating matrices and Gaussian
elimination with codeword weights; compare graph coloring enumeration with
incidence-code coefficients; recover all digits from a single predicted rank
integer; and verify the exact approximation inequalities. The weighted
rounding tests inspect every coloring of their sampled graphs. No check
attempts to numerically determine a tensor's asymptotic rank.

## Paper II: convex reachability and projection depth

### Mathematical obligations checked

1. **Reachability model.** Depth counts dependent face operations. Free
   mixtures inherit maximum parent depth, and arbitrary finite breadth is
   permitted. This is a geometric restriction on generated output iterates.
2. **No hidden support.** A point in a face cannot be a positive convex
   mixture containing any point outside that face. This forces each local
   move to start from a face containing a previously reachable support vertex.
3. **Equality, not just containment.** Induction proves the upper reachable
   set; parallel paths to all vertices in the graph ball followed by one
   mixture prove the converse. Compactness handles limits at fixed depth.
4. **Source quantifiers.** The imported family works for every fixed
   alpha in (0,1) on one family of polytopes for each prescribed s(n).
   Rational approximation of the objective loses only a smaller exponent
   beta = (1+alpha)/2, and is chosen independently of alpha.
5. **Quadratic transfer.** The exact difference identity has both terms
   nonnegative, proving uniqueness of the selected optimizer. The rational
   scale t_n = n^2*(1+q_0/Delta) forces the additive progress loss <= n^-2.
   The comparison n^-beta + n^-2 < n^-alpha holds eventually for every fixed
   alpha, with the same chosen family.
6. **Randomization.** Each successful realization has at least the required
   local depth, so success probability p implies expected depth >= p times
   the same deterministic lower-bound sequence.
7. **Normalization.** A rational translation and uniform scaling preserve
   faces, mixtures, local depths, and relative objective progress. The new
   objective is exactly half the squared norm and still has identity Hessian.
8. **Limits.** No polynomial coefficient-bit-length bound is imported. The
   result concerns relative gap, facet count, and the stated local model.
   Knowing the optimum does not authorize a new seed in that model. Global
   optimization or projection oracles and unrestricted affine extrapolation
   are outside it. The strongly polynomial QP input is used only for the
   unrestricted comparison.

## Novelty assessment

The inspected catalog and targeted primary-source search did not reveal the
exact rank realization with these hardness statements or the exact
convex-reachability/projection-depth formulation. Related results do exist:
character enumeration via alternating-form ranks; code weight-enumerator
hardness; Rossmann's graphical group counting; the Hexagon subgroup and
conjugacy-class manuscript; and active-set bounds for convex quadratic
maximization. The manuscripts distinguish their target invariants, input
representations, and update rules from those antecedents.

The proposed contributions should be assessed on their stated proofs and
assumptions. No worldwide first-result or publication-level significance
certification is claimed.

## Document verification

The final combined report has 24 pages: a five-page overview, the 12-page
group-rank paper, and the seven-page convex-mixing paper. Every page of the
component PDFs was rendered with Poppler and visually inspected. No clipping,
missing glyphs, unreadable equations, or unresolved-reference markers were
found. All fonts in the combined PDF are embedded. Internal document
bookmarks and external source links are retained in the assembled report.
