# Separate AI-agent review of the weighted one-gauge summation proposal

## Verdict and scope

**Mathematical verdict: accepted, with no unresolved mathematical defect found.** The common weighted-cover theorem in the main `report.tex` and `report.pdf` in this archive follows from the exact current `OneFrame` and `Gains` interfaces. Its constants fit the current volume-exponent margins. Both actual callers can satisfy its hypotheses and recover their existing public inequalities without changing any global parameter.

This is a separate source-and-mathematics review by another AI analysis agent, not a Lean compilation, human peer review, or re-verification of the complete GRH development. The reviewer read the current theorem bodies and both adapters at pinned commit `42fef19fc350f962f2764d4f969997453437fe61` and ran the accompanying arithmetic script. The script's finite checks are supplementary. The universal exponent arguments below do not depend on those samples.

## 1. Exact source interfaces checked

All paths here are relative to `Analysis/GeneralizedRiemannHypothesis/Lean/grh/src`.

| Interface | Source | Review result |
|---|---|---|
| One-gauge integral estimate | `New/Spanning/Frames/OneFrame.lean:705` | Exact cost is Λ^(1500000 n^3 + 1) times Λ_i^(25000 n^2), with the stated shell normalization. Requires the q head and one position ball; no measurable f or measurable set hypothesis. |
| Unconditional floor-mass square estimate | `Frames/Gains.lean:340` | Gives M² ≤ V² Q on positions. |
| Conditional depth square estimate | `Frames/Gains.lean:413` | Allows its depth assertion only when its parameter is <1. With parameter τ² it gives M² ≤ (V τ^s)² Q, including τ≥1 through the floor-mass branch. |
| Finite ideal depth | `Frames/FiniteShells.lean:133` | Uses exponent 10n·99n=990n², so the common 1200n² condition implies it. |
| Finite one-gauge cover | `Frames/FiniteShells.lean:161` | For every finite-index ideal, including an empty shell, supplies Λ_J ≤ Λ [R:J]². |
| Finite zeta bound | `Frames/StandardLevel.lean:533` | `idealZeta_le_two` really exists and states precisely the needed bound. |
| Countable ideal indexing | `Lib/SiegelWeil/Mass.lean:247–253` | Derives countability from a finite sum of nonzero inverse-index weights; no countability of the integer ring is assumed. |
| Real one-gauge cover and depth | `Frames/RealShells.lean:415–456` | Existing proof uses a singleton gauge of scale L·2^i; its loss is exactly Λ(2^i)². The depth input has the required 1200n² exponent. |
| Existing real consumer | `Frames/RealShells.lean:465–525` | Already has all mass, gain, head, support, and residual-exponent conditions. |

## 2. Root and minimum argument

Write a=1500000n³+25000n²+1, b=50000n², c=400n², d=1200n² and e₀=min(1,e). Since n≥1, c is nonzero. Gauge properties give 2≤Λ<∞; every height satisfies 1≤H<∞. Consequently Λ^d/H is strictly positive and finite, so a positive finite root τ with τ^c=Λ^d/H exists. Multiplying by H uses only H≠0 and H≠∞ and gives τ^c H=Λ^d exactly.

The proof correctly obtains two independent bounds:

1. f² ≤ (V e₀^s)² Q, from the external gain when e<1 and from the floor-mass bound otherwise.
2. f² ≤ M² ≤ (V τ^s)² Q. For the second bound, `formMajorant_sq_le` is applied with parameter τ². Its premise τ²<1 implies τ<1, so the depth hypothesis applies at τ and its height condition is equality.

Only after these bounds are available does the proof set g=min(e₀,τ). Taking the corresponding branch of the total order gives f²≤(V g^s)² Q. This order is essential: directly asserting depth at g would be invalid when g<τ, since Λ^d≤g^c H need not hold. The draft does **not** make that mistake.

Because g≤e₀≤1, g≤τ and q_cost=c(b+κ) satisfies q_cost+r≤s, natural-power monotonicity gives

    g^s ≤ g^(q_cost+r) ≤ τ^q_cost e₀^r
        = e₀^r (Λ^d/H)^(b+κ).

Combining this with the one-gauge estimate yields the exact single-piece expression

    I(S,f) ≤ H^(-κ) V e₀^r Λ^(a+d(b+κ)) C.

There is no near/far threshold, no implicit strict inequality at τ=1, and no loss from replacing a height by a dyadic upper bound.

## 3. Universal coefficient checks

For every integer n≥1 and 0≤κ≤9n:

    q_cost = 20000000 n^4 + 400 κ n^2
           ≤ 20000000 n^4 + 3600 n^3
           ≤ 20003600 n^4 ≤ 90000000 n^4.

An exact nonnegative certificate for the available volume-exponent margin is

    90000000 n^4 - q_cost
      = 69996400 n^4 + 3600(n^4-n^3) + 400 n^2(9n-κ).

The output loss is

    a+d(b+κ)
      = 60000000 n^4 + 1500000 n^3 + 25000 n^2 + 1 + 1200 κ n^2
      ≤ 60000000 n^4 + 1510800 n^3 + 25000 n^2 + 1
      ≤ 61535801 n^4 ≤ 100000000 n^4.

An exact nonnegative certificate for the last margin is

    100000000 n^4 - [a+d(b+κ)]
      = 38464199 n^4 + 1510800(n^4-n^3)
        + 25000(n^4-n^2) + (n^4-1) + 1200 n^2(9n-κ).

The finite caller's final absorption has margin

    1000000000 n^4 - [100000000 n^4 + 1287n + 1]
      = 899998712 n^4 + 1287(n^4-n) + (n^4-1).

The real caller's recovery of its old intermediate bound has margin

    400000000 n^4 - [100000000 n^4+1]
      = 299999999 n^4 + (n^4-1).

All summands on the right are nonnegative under the actual hypotheses. Thus none of the constants depends on an experimental range of n or on an unstated eventual-large-n assumption.

## 4. Countability, support and measurability

**Countability must remain explicit.** The common theorem should have `[Countable index]`, as in the draft, unless it explicitly derives countability from a finite weighted sum. One cannot use countable union subadditivity over an arbitrary uncountable index type merely because each set has a bound. For finite ideals, each weight `(cardQuot J)^(-m)` is nonzero because the index is a positive finite natural number; `idealZeta≤2` therefore implies countability of the entire index subtype. The existing Mass proof demonstrates exactly this construction. The real index is ℕ.

**The pieces need not be measurable or disjoint.** The existing one-frame result bounds arbitrary f on arbitrary S by a measurable square-root majorant on a position ball. The current `lintegral_iUnion_le` and support-restriction argument also accepts the arbitrary covering sets used here. Overlap only weakens the upper bound. The theorem does not need an exact partition or any measure equality.

**The selected auxiliary gauges need not depend measurably on the index.** They are witnesses for individual inequalities followed by a countable scalar sum; there is no integration in the index parameter and no joint-measurability claim.

**The support cover is sufficient.** The full lower integral equals the restricted integral on the union because f vanishes outside its support. At finite places, `exists_denominator_ideal` plus `mem_positions_of_formMajorant_ne_zero` gives this cover from f≤M. At the real place the current dyadic shells cover every group element.

## 5. ENNReal endpoint and infinity audit

The theorem is correctly formulated for nonnegative extended reals. It needs no extra finiteness assumptions on V, C, f, or the majorant.

| Case | Why the proof remains valid |
|---|---|
| e=0 | The external gain, with s≥90000000 n⁴+r>0, forces f²≤0 and hence f=0 on the covered support. The natural-power proof also handles 0^0 when r=0 correctly. |
| e=1 or e>1, including e=∞ | e₀=1 and the floor-mass square bound supplies the e₀ gain. No use of an external gain premise is made. |
| τ=1 | The conditional depth premise is not invoked. The floor-mass branch gives the required square bound. |
| τ>1 | Same; the coefficient τ^s only enlarges that bound. g still satisfies g≤1 because g≤e₀. |
| H=1 | The root is finite and >1; the height cancellation and the weight H^(-κ)=1 remain valid. |
| κ=0 | The weight is 1, and all algebra is valid. Finite total weight then implies only finitely many indices; with a countable-index hypothesis the theorem also remains true for an infinite bound. |
| V=∞, C=0, or C=∞ | The proof never divides by these quantities. Taking the smaller gain by cases, multiplying inequalities by nonnegative ENNReals, and factoring nonnegative sums remain valid even under 0·∞=0. |
| Empty piece | The per-piece integral is zero; finite `exists_gauge_idealShell_subset` explicitly handles emptiness. |
| Empty index | Support coverage forces f=0; the weighted sum and full integral are zero. |

All actual cancellations concern positive finite H and its powers (and, if written that way, positive finite Λ). No inference divides by the head density, V, C, e₀, g, or an integral. Factoring `∑' weight_i * B` uses ENNReal's unconditional tsum multiplication identity, not a real-valued convergence theorem that would require B finite.

## 6. Finite caller review

Index by finite-index ideals, set H_J=cardQuot J and S_J=idealShell J, and choose each auxiliary gauge using the existing theorem. The finite depth exponent is 990n², strictly below the common 1200n²; monotonicity in Λ≥1 transports the common hypothesis in the correct direction.

Set κ=m. `zeta_le_and_le_card` gives m<9n, so κ≤9n. `idealZeta_le_two` gives the series bound and countability. The old proof already establishes the required volume exponent from the current rank hypothesis, and its floor-mass choice is V=2^(1287n). Its external gain lacks V, but multiplying its right side by V²≥1 supplies the common gain premise.

After the new theorem, use the existing `shellNormalization≤massRatio`, then the factor 2 from the zeta sum and V=2^(1287n) are bounded by Λ^(1287n+1). The preceding coefficient certificate recovers exactly the old Λ^(10^9n^4) public statement. The three direct consumers use only that statement and require no new hypotheses.

Be precise in exposition: `idealZeta` here is the finite-index ideal sum of the semilocal integer ring P.integers. The proof does not introduce or need a new identification with the classical Dedekind zeta function.

## 7. Real caller review

The current construction already uses one gauge at scale L·2^i, with loss equal to Λ H_i² and H_i=2^i. Retain the existing geometric deep-vector argument and coverage. Set κ=1, so κ≤9n follows from n≥1, and use the exact geometric weight sum 2.

All other inputs are already present in `formConst_mul_lintegral_le`: V, the gain ofReal(t⁻¹), both heads, the cut condition, the Haar measure instance, the floor-mass bound, and a natural r with s=10^8n⁴+r. The existing `r_le` proves the new theorem's volume-exponent premise unchanged.

The new intermediate bound has `2 Λ^(10^8n^4)` in place of `Λ^(4·10^8n^4)`. Since 2≤Λ, the nonnegative exponent certificate above proves the existing intermediate bound, after which the rest of the normalization and public real estimate can be reused verbatim.

## 8. Nonduplication and deletion claims

A source-wide lexical search confirms that the only executable uses of `Gauge.IsShell` outside its defining module are the finite and real constructors; the only imports of the shared module are the two caller modules. `Lengths.lean` has documentation references. This is adequate evidence for the proposed source edit scope, though an integrated rebuild remains the final dependency check.

The closest historical archimedean proposal, checked in primary text, preserves `hasDeepVector_of_notMem` and changes its upstream geometric proof. This proposal must leave those prospective changes in place and not count their old code as a new deletion. The common weighted summation layer remains distinct. The direct finite ideal sum and clipped-root idea already occur in the upstream compact source; the draft attributes that antecedent accurately.

The manuscript correctly distinguishes the 308-line gross superseded span from net savings. A low-hundreds net reduction is a planning estimate pending implementation, not a measured result. It would be inaccurate to advertise removal of all FiniteDepth, all RealShells, or all finite-place analysis.

## 9. Requested presentation changes

No mathematical correction is required. Two notation improvements were sent to the author:

1. Use a separate symbol such as 𝒵 for the generic total-weight bound; the finite caller already uses Z for its subgroup and `Z.massRatio`.
2. Use `q_cost` or another symbol for the exponent c(b+κ), because q already denotes one of the head sequences.

The required next verification step is the current-interface Lean implementation and compilation of the generic theorem, both caller adapters, and their downstream closure. The present artifact does not claim that step has occurred.
