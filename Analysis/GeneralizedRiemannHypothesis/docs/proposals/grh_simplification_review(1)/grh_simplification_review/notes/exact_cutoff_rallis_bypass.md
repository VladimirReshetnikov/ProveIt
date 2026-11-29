# Exact finite cutoff: remove the universal Rallis-series layer

## Recommendation and provenance

Port the **exact finite cutoff / direct coefficient-pairing argument** from the pinned compact companion into the linked readable edition. This is a genuine mathematical change already realized in the companion, not a proposal to minify Lean. Credit its source explicitly; it is not original mathematics discovered in this review.

Readable revision: `VladimirReshetnikov/ProveIt@cb598e155abe988e665222b7865f30f2c10bebef`.

Companion revision: `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, directory `grh-compact`. Its exact revision is linked by the readable README. Local checkout: `review_core/upstream_compact`.

The prior Rallis intersection-count and double-lattice-zeta proposals replace the local counting estimates but retain convergence, a global bounded-function Rallis operator, contraction/injectivity, and disjoint-support gluing. This proposal removes that stronger intermediate contract. The novelty audit agent has checked the live and historical proposal inventory and found no previous proposal of this mechanism. It is additional relative to that collection, though present in the compact companion.

## 1. What the current proof proves unnecessarily

The readable development constructs

\[
 (R_A y)(g)=\sum_{\gamma\in G_f/K_A}
      \rho_M(\gamma)\,y(g\gamma),\qquad
 \rho_M(\gamma)=\bigl(b(\det\gamma)\Delta_f(\gamma)^M\bigr)^{-1}.
\]

It proves absolute coefficient summability, uniform convergence on bounded functions, continuity, automorphy, level preservation, commutation with real convolution, factorization over disjoint sets of places, and injectivity by a near-identity norm estimate. It then makes an endomorphism on every space of principal-level forms, restricts it to good forms, and compares its determinant between inner forms.

The GRH consumers only need:

1. Injectivity of the *particular theta lifts* in the stable range.
2. Their exact Gram forms as convergent scalar sums of common Hecke matrix coefficients.
3. Equality of the determinants of the two Gram operators after their explicit scalar factors are removed.
4. A scalar rank-one Euler product for the CM character lift.

None of these requires an operator on every bounded automorphic function. The compact companion contains no `rallisSeries` or `rallisOperator` declaration or reference.

## 2. The decisive cutoff theorem

Let the source have rank n, the target rank M > 2n. Let A be a finite set of finite places, and let f be a Weil vector whose A-part is the standard vacuum. Write K_A for the finite adelic points integral at every place in A (and its conjugate, under the repository's `localLevel` convention). There is a second test vector f_A^\vee such that, for every adelic group element g,

\[
 \langle f_A^\vee,\omega(g)f\rangle
   =\mathbf1_{K_A}(g_f)\langle f,\omega(g)f\rangle. \tag{Cutoff}
\]

The equality is exact. It inserts no unspecified scalar, approximation, or norm loss.

Source: compact `Lib/SiegelWeil/RallisInner/SharpData.lean`, `exists_integral_isotropic_frame` (234–240), `exists_dual_datum` (242–278).

### Construction and why it works

The available finite Weil data provides an integral finite adele c with c\bar c=-1. Choose an M by n integral isotropic frame X with X*X=0 and n designated rows equal to the identity; concretely use the rows of I_n and cI_n, with zero rows appended. Choose a finite adele z supported on the conjugate closure of A, with \bar z=-z and |z_w|>1 on that support. In the source this is `idem A.conjClosure * (j / N : E)`, with N chosen to ensure the inequalities.

Then

\[
 u=I+zXX^*,\qquad u^*u=I,
\]

because (XX*)²=X(X*X)X*=0. If u0:{1,...,n} -> {1,...,M} picks the identity rows, put

\[
 \delta_A=\mathbf1_{A\cup\bar A}\sum_{k=1}^n e_{(u_0(k),k)},\qquad
 \kappa=\operatorname{onHom}(1,u),\qquad
 f_A^\vee=H(\delta_A)\,\omega(\kappa)
          \bigl(\Delta_f(\kappa_f^{-1})f\bigr).
\]

Here H is the finite Heisenberg operator and kappa is the induced action on Hom(S,T); this is the actual source witness (its `finHeisOp`, `G.onHom`, and `finMultiplier` notation). It acts trivially at real places. The finite multiplier is essential for coefficient one on K_A; omit neither it nor the translation.

For integral g, move the vacuum projections across the two inner-product slots and use the standard finite multiplier identity. This gives the first branch of (Cutoff), with coefficient exactly one.

For a nonintegral g, replace it by its inverse if needed and choose a place w and an entry a of g of maximal absolute value in its row, with |a|>1. Here is the fixed-vector argument behind the vanishing branch. Let h be the induced source-group action and let kappa be the target action above; they commute. For each integral scalar d choose q to be a single-coordinate vector in one of the identity rows, with coordinate d sigma, where |sigma|=1/max(|z_w|,|a|). Row maximality makes hq integral, and the bound |z_w sigma|≤1 makes kappa q integral. Therefore the finite Heisenberg operator at

\[
 y=\kappa hq
\]

fixes both omega(kappa)f and omega(h)f: pull it through the first operator to hq, and through the second to kappa q, then use vacuum invariance. Pulling that same operator past the additional translation H(delta_A) multiplies the first vector by the Heisenberg commutator character. Unitarity of the inner product says that a nonzero coefficient forces that character to be one. For the chosen coordinate q, its nonintegral part is precisely

\[
  \psi_w(z_w a\sigma d)=1\quad\text{for every }d\in\mathcal O_w,
\]

Nondegeneracy of the conductor-zero additive character forces z_w a\sigma to be integral. But

\[
 |z_w a\sigma|=\min(|z_w|,|a|)>1,
\]

a contradiction. The source handles the conjugate place and inverse matrix through `mem_intGL` and the unitary identity. The coordinate details are important when porting, but the proof's mathematical core is this elementary valuation contradiction.

**Crucial budget observation:** no height bound or uniform norm bound for f_A^\vee is needed. It is used only as a dual analytic test vector. Its denominators may grow with A. Once (Cutoff) is applied, every integral contains the *same original integrable coefficient* multiplied by an indicator. Thus dominated convergence is available without bounding the family of auxiliary vectors.

## 3. Injectivity without invertibility of a global series

Let f=v\otimes F, with F sharp for the level J off S0, of nonzero mass c. Assume theta_f(y)=0. For every rapidly decreasing y' and every finite A disjoint from S0, the doubling inner-product formula applied to (f_A^\vee,f) gives

\[
 0=\langle\theta_{f_A^\vee}(y'),\theta_f(y)\rangle
  =\operatorname{vol}[U(T)]\int_{g_f\in K_A}
       \langle f,\omega(g)f\rangle
       \langle y',R(g)y\rangle\,dg.
\]

Doubling already proves absolute integrability of the last integrand. Let A increase through finite subsets of S0^c. The sets K_A decrease to K_{S0^c}; dominated convergence shows the limiting integral is zero. Sharpness evaluates the finite integral exactly, giving

\[
 0=c\int_{G_\infty}
       \langle v,\Omega(x)v\rangle\langle y',R(x)y\rangle\,dx. \tag{*}
\]

Since c is nonzero, the real matrix coefficient convolution of y is orthogonal to all rapidly decreasing translates of y. Pairing against that convolution itself, by a second absolutely convergent integral, proves it vanishes. If v is the required edge vector, its real coefficient integral on the source type is the existing nonzero scalar Z. Taking y'=y in (*) gives Z\|y\|²=0, hence y=0.

Sources:

- compact SharpData `partialIntegral` (203), `tendsto_partialIntegral` (229–232).
- compact `Lib/Weil/CompactLift/RallisFormula.lean`, `IsSharp.partialIntegral_eq` (196–213), `integral_eq_zero_of_lift_eq_zero` (221–228), `realConv_eq_zero_of_lift_eq_zero` (236–242), `rallis_inner_product_euler` (250–266).
- readable replacement targets: `Lib/SiegelWeil/RallisInner/SharpData.lean`, `realConv_eq_zero_of_lift_eq_zero` (306–357), `exists_petersson_formLift_eq_rallisSeries` (367–421), and the proof of `rallis_inner_product_cosetTerm` (431 onward).

The rank requirement remains M>2n. There is no parameter redesign and no change to the delicate logarithmic errors.

## 4. Exact norm sums directly from integrability

The same doubling theorem proves integrability of the actual scalar matrix-coefficient integrand. Partition the adelic group into the open cosets of the subgroup integral off S0. Countable additivity of an integrable function gives an absolutely convergent sum of its coset integrals. The vacuum identity extracts rho_M(gamma), and sharpness evaluates the remaining finite integral. The result is the existing exact public contract

\[
 \langle Ly',Ly\rangle
  =A c\sum_\gamma\rho_M(\gamma)\langle y',R(\gamma)y\rangle,
 \qquad A\ne0.
\]

This proves convergence of the scalar pairings actually used, without proving that the bare coefficients have an l1 sum or that a global function-valued series converges uniformly.

Compact source: `hasSum_partialIntegral_coset` (SharpData208–223), and the second half of `rallis_inner_product_euler`.

Retain the readable theorem name `rallis_inner_product_cosetTerm` if desired. Its statement already includes exactly what downstream lift injectivity and Gram formulas require. Thus most one-lift consumers can remain unchanged.

## 5. Remove the universal Rallis operator from determinant comparison

The readable source already has the needed replacement helper:

`New/Spanning/Multiplicities/EqualMultiplicities.lean`, `exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` (138–182).

Suppose two already-defined Gram forms B on V and B' on V' have sums

\[
 B(x,y)=a\sum_i\langle x,p_i y\rangle_V,\qquad
 B'(x,y)=a'\sum_i\langle x,p_i y\rangle_{V'},
\]

with the same p_i in the universal Hecke algebra. The paired evaluation image in End(V)×End(V') is finite dimensional, hence closed. Every finite partial sum belongs to its scaled matrix-coefficient image. Their limit does too. Therefore some *one* Hecke algebra element p simultaneously represents B/a and B'/a'. This is already formalized; no topology of a completed Hecke algebra or convergence of the p_i themselves is needed.

Apply this directly to:

- the Gram form from `exists_hasSum_inner_triangleFirstLift` on Y0;
- the Gram form from `exists_hasSum_inner_singleLift` on W_j.

Then use existing `det_heckeOnGood_eq` and `normDet_sq_eq_pow_mul_det`. This yields the determinant cancellation formerly mediated by `rallisOperator`, `rallisOnGood`, and `rallisProduct`. A local family p(j,twist) suffices; it never needs to be defined on every V at once.

Compact end-to-end witness: `New/Rows/RowVolume.lean`, `Data.volume_iota_eq_prod_liftVolume` (36–65). It chooses paired p's directly and feeds their Y0 actions into the existing triangle Gram identity.

Readable targets:

- `New/Determinant/Norms/AdjointThetaLift.lean` 734–739 and 745–832: `liftSeries`, existence of a corresponding principal form, endomorphism construction, `rallisOperator`, coefficient identity. Keep `two_mul_card_rowIndex_lt` (741–743), moving it if necessary.
- Same file 1002–1013: replace `exists_adjoint_singleLift_comp_eq` by direct use of the already-existing `exists_hasSum_inner_singleLift`.
- `New/Spanning/Multiplicities/EqualMultiplicities.lean` 281–331: universal `exists_hecke_eq_rallisOperator`, `rallisOnGood`, and its determinant comparison can go. Keep the paired Gram helper and `det_heckeOnGood_eq`.
- `New/Determinant/Chain/NormOfChain.lean`: replace universal Rallis choices with paired Gram choices in the first-lift and single-lift comparison. Preserve the existing triangle recurrence and exact scalar normalization. This is independent of whether the earlier exchange-sweep/Gram simplification proposals have been implemented.

## 6. The rank-one Euler-product consumer must also migrate

Do not claim full deletion after fixing injectivity alone. The current `New/OneLift/HeckeValues/CharacterLiftNorm.lean` (442–484 and 562–566) explicitly uses `vacuumSum` and `rallisSeries_const`; SharpData856–920 proves `vacuumSum_pair` and `vacuumSum_eq_L_div_eulerProd` through the generic series.

Use the compact proof's scalar finite-product induction. At a conjugate pair {w,wbar}, enumerate U(1) cosets by Z when split and a singleton when inert; sum the resulting geometric series to the required Euler factor. For a finite union of such pairs, the coset partition identity multiplies the partial integral by that factor. Exhaust the places and use the existing convergence of the Hecke Euler product and the integrable partial integral. This gives the CM norm identity directly.

Compact sources:

- SharpData `exists_hasSum_vacuumCoeff_at_place` (485–511).
- `New/Exchange/CharacterLiftNorm.lean` 197–231: finite-product induction and `tendsto_partialIntegral` replace the generic `vacuumSum` machinery.

This retains all Euler factors and the leading norm constant. It changes how the limit is organized, not its value.

## 7. Honest size accounting

Current full module sizes:

| Module | Physical lines |
|---|---:|
| `Lib/SiegelWeil/NeighbourLattices.lean` | 696 |
| `Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` | 664 |
| `Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` | 670 |
| Total gross module region | 2030 |

The companion has none of these three modules. Preserve/rehome the small definitions `vacuumCoeff`, `cosetRep`, the necessary coset-representative identities and any genuinely shared utilities. Replace the analytic consumers as above.

**Do not call all 2030 lines additional savings.** The union of regions already identified by `rallis-intersection-count/audit/regions.tsv` and `grh_simplification_42fef19f/.../audit/source_manifest.json` covers 1212 of these lines (including the whole 696-line neighbour module). There are 818 physical lines outside that union, before considering caller wrappers. In particular, 509 of the 670-line RallisSeries file are outside those previous region lists, and 309 VacuumCoefficients lines are outside them. An exactly delimited 157 further current wrapper lines become unnecessary: AdjointThetaLift734–739,745–832,1002–1013, and EqualMultiplicities281–331. These are candidate gross regions, not a measured post-proposal net diff.

New readable code is needed for the cutoff construction, its local phase argument, exhaustion, direct norm partition, and the rank-one finite-product proof. The compact counterpart indicates the addition is manageable: cutoff plus isotropic-frame construction occupies 45 lines; exhaustion 10; the direct sharp-data evaluation and zero-lift argument about 50; the coset partition about 28. Those compact counts are evidence of a short argument, not a fair line-for-line readability budget.

The substantive gain is removal of an entire independent analytic contract: arbitrary bounded-function convergence/injectivity. The port should report actual net savings only after all consumers and the terminal theorems build. Do not claim a huge fraction of the whole proof disappears.

## 8. Acceptance criteria and remaining work

1. Port the exact cutoff theorem into a module importing finite Weil operations but neither neighbour counts nor either UnramifiedSeries module.
2. Prove the original `rallis_inner_product_cosetTerm` statement, including injectivity, from doubling, cutoff, sharpness, and the archimedean edge scalar.
3. Replace universal Rallis operators by direct paired Gram-form comparison using the helper already present.
4. Migrate the scalar character-lift norm by finite partial-integral Euler induction.
5. Move the few surviving coefficient/coset definitions to a minimal file and remove the three old imports from the terminal closure.
6. Build `src/Main.lean` and replay/print the axioms for all five endpoint declarations. No independently checked full port is claimed by this review.

The compact source is a concrete integration witness and mathematical starting point, but it is a separate development with renamed definitions and a different file organization. A patch cannot safely be made by copying four declarations verbatim.

## 9. External-use audit

`audit_rallis_bypass.py` records hashes, physical and comment-stripped code counts, prior-target unions, exact wrapper ranges, direct import edges, and lexical declaration uses outside the three candidate modules. The generated files are in `rallis_audit/`. It caches and searches the whole readable source tree, preserving source line numbers after nested-comment removal.

The genuine external uses are the four families listed above and the small coefficient/coset interfaces to retain. Apparent external uses of `IsNeighbourVector` in `New/UpperBound/Seesaw` refer to a different type explicitly declared at `NeighbourLattice.lean111`; they do not use `New.SiegelWeil.IsNeighbourVector`. A `cosetRep` in `New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` is a local let-binding. `MapsNeighbour.of_smul` is unrelated to the `DirectSum.of_smul` occurrence in `Lib/Cohomology/Hodge/CupProduct.lean`.

The three modules contain no typeclass instance declarations or `[simp]` attributes. This removes an important source of hidden automatic dependencies. Still, the audit is lexical and reviewed, not an elaborated Lean dependency certificate; final import deletion and a complete build are mandatory.
