import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientCutoff

/-! The common-clock principal coefficients have a uniform cap at the quarter-scale radius. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorQuarterCoefficientBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalFiniteSum (sum_singleton)
open GaussianRationalHorner (canonical canonical_congr ofGaussian_canonical qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (power power_succ bound_congr bounded_product_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open NonprincipalTaylorWideWeight (scaledWeight)
open NonprincipalTaylorWeightBounds (weight)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveWeight (quarterScale quarter_weight radius_read)
open PrincipalTaylorCoefficientCutoff (term_factor unitSample)
open PrincipalTaylorCoefficientProgram (body body_at coefficient data summand)
open PrincipalTaylorCommonClock (commonCoefficient)
open PrincipalTaylorCommonCutoff (cutoffCostAt cutoff_distance_at report_integral_radius_at)
open PrincipalTaylorPoleCorrection (boundaryCoefficient boundaryValue mean_bounded)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorWideCutoffTail (reducedAnchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_products (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem quarter_disk (J : PTm n) :
    Γ ⊢[PRAAx] bounded (quarterScale J)
      (NonprincipalTaylorWideWeight.radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4) :=
  bound_congr (radius_read J) (quarter_numerator J) (.eqRefl _)
    (radius_bounded (monus (num 4*anchor J) one) (num 4) (Common.one_le_succ (num 3)))

private theorem singleton_weight (p J j : PTm n) :
    Γ ⊢[PRAAx] bounded (scaledWeight p (anchor J) j one (quarterScale J)) one one := by
  have e : Γ ⊢[PRAAx] unit (num 9*zero) ≐ one :=
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_zero two)
  have h := quarter_weight p J j one zero (le_congr e.eqSymm (.eqRefl _) (le_refl one))
  exact bound_congr (.eqRefl _) (.eqRefl _) (pw_zero two) h

private theorem singleton_head (q J p j : PTm n) :
    Γ ⊢[PRAAx] bounded (qmul (power (quarterScale J) j) (coefficient one p q (anchor J) j)) one one := by
  let A := anchor J
  let Z := power (quarterScale J) j
  let u := unitSample q one
  let X := summand p q A j one
  have hc : Γ ⊢[PRAAx] canonical X := qmul_canonical _ _
  have singleton : Γ ⊢[PRAAx] coefficient one p q A j ≐ X :=
    GaussianRationalFiniteSum.sum_singleton body (data p q A j) (body_at zero p q A j) hc
  have e := (qmul_congr (.eqRefl Z) (singleton.eqTrans (term_factor p q A j one (le_refl one)))).eqTrans
    (swap_products Z u (weight p A j one))
  have hUnit : Γ ⊢[PRAAx] bounded u one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr e.eqSymm (one_mul _) (.eqRefl _) (bounded_product_one hUnit (singleton_weight p J j))

private theorem shifted_singleton_head (q J p j : PTm n) :
    Γ ⊢[PRAAx] bounded (qmul (power (quarterScale J) j)
      (qmul (radiusPoint (monus one (eqb j zero)) one) (coefficient one p q (anchor J) (monus j one))))
      (anchor J) one := by
  let A := anchor J
  let R := quarterScale J
  let b := radiusPoint (monus one (eqb j zero)) one
  let k := monus j one
  let C := coefficient one p q A k
  have bCap : Γ ⊢[PRAAx] bounded b one one :=
    bounded_radius_mono_one (Common.monus_le_self _ _) (radius_bounded _ _ (le_refl one))
  have rCap : Γ ⊢[PRAAx] bounded R A one := report_integral_radius_at 3 J R (quarter_disk J)
  refine .orE (zero_or_succ j) ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have hj : Δ ⊢[PRAAx] j ≐ zero := Prf.hyp0
    have eq : Δ ⊢[PRAAx] b ≐ GaussianRationalHorner.qzero := by
      have bit := eqb_of_eq hj
      have bv : Δ ⊢[PRAAx] monus one (eqb j zero) ≐ zero :=
        (congrMonus (.eqRefl one) bit).eqTrans (monus_self one)
      exact GaussianDominantPairAlgebra.radius_congr bv (.eqRefl one)
    have read := (qmul_congr (.eqRefl (power R j))
      ((qmul_congr eq (.eqRefl C)).eqTrans (qmul_zero_left C))).eqTrans (qmul_zero_right (power R j))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded A one (le_refl one))
  · let Δ := (j ≐ succ (pred j)) :: Γ
    have hj : Δ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have pk : Δ ⊢[PRAAx] j ≐ succ k := by
      have e : Δ ⊢[PRAAx] k ≐ pred j :=
        (congrMonus hj (.eqRefl one)).eqTrans ((succ_monus_succ (pred j) zero).eqTrans (monus_zero _))
      exact hj.eqTrans (congrSucc e.eqSymm)
    have hPower : Δ ⊢[PRAAx] power R j ≐ qmul (power R k) R := by
      have same : Δ ⊢[PRAAx] power R j ≐ power R (succ k) := by
        ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl R,pk]
      exact same.eqTrans (power_succ R k)
    have e := (swap_products (power R j) b C).eqTrans
      (qmul_congr (.eqRefl b) ((qmul_congr hPower (.eqRefl C)).eqTrans
        ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))))
    have h := bounded_product_one (Γ := Δ) bCap.wk (bounded_product_one rCap.wk (singleton_head q J p k))
    exact bound_congr e.eqSymm (by ipra_ring) (.eqRefl _) h

private theorem singleton_boundary (q J p j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (qmul (power (quarterScale J) j) (boundaryCoefficient q one p (anchor J) j))
      one one := by
  let A := anchor J
  let Z := power (quarterScale J) j
  let l := PrincipalTaylorPoleCorrection.mean q
  let r : PTm n := radiusPoint one one
  let W := weight p A j one
  have e := (swap_products (Γ := Γ) Z l (qmul r W)).eqTrans (qmul_congr (.eqRefl l) (swap_products Z r W))
  have h := bounded_product_one (mean_bounded q hq)
    (bounded_product_one (radius_bounded one one (le_refl _)) (singleton_weight p J j))
  exact bound_congr e.eqSymm (by ipra_ring) (.eqRefl _) h

/-- A cap for the literal regularized common-clock coefficient,
independent of truncation, clock, and degree. -/
def commonCoefficientCap (q J : PTm n) : PTm n :=
  cutoffCostAt 3 q (anchor J)+(monus (anchor J) one+anchor J+one)

ipra_subst commonCoefficientCap
  [PrincipalTaylorCommonCutoff.subst_cutoffCostAt,QuarticTaylorCoefficientProgram.subst_anchor]

theorem common_scaled_bound (q J N p j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (qmul (power (quarterScale J) j) (commonCoefficient q N p (anchor J) j))
      (commonCoefficientCap q J) one := by
  let A := anchor J
  let R := quarterScale J
  let Z := power R j
  let a := radiusPoint (monus A one) one
  let b := radiusPoint (monus one (eqb j zero)) one
  let C := coefficient one p q A j
  let P := coefficient one p q A (monus j one)
  let W := boundaryCoefficient q one p A j
  have read := (qmul_add (Γ := Γ) Z (qadd (qmul a C) (qmul b P)) W).eqTrans
    (qadd_congr ((qmul_add Z (qmul a C) (qmul b P)).eqTrans (qadd_congr (swap_products Z a C) (.eqRefl _))) (.eqRefl _))
  have leading := bounded_product_one (Γ := Γ) (radius_bounded (monus A one) one (le_refl _)) (singleton_head q J p j)
  have initial : Γ ⊢[PRAAx] bounded (qmul Z (commonCoefficient q one p A j)) (monus A one+A+one) one :=
    bound_congr read.eqSymm (by ipra_ring) (.eqRefl _)
      (bounded_sum_one (bounded_sum_one leading (shifted_singleton_head q J p j)) (singleton_boundary q J p j hq))
  have can : Γ ⊢[PRAAx] canonical R :=
    canonical_congr (radius_read J).eqSymm (ofGaussian_canonical _ _ (Common.one_le_succ (num 3)))
  have cost := cutoff_distance_at 3 q one (monus N one) p J R j zero (Common.one_le_succ two) hq
    can (quarter_disk J)
    (le_congr ((congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_zero two)).eqSymm
      (.eqRefl _) (le_refl one))
  have align : Γ ⊢[PRAAx] qmul Z (commonCoefficient q (one+monus N one) p A j) ≐
      qmul Z (commonCoefficient q N p A j) := by
    ipra_congr (qmul (var 0) (commonCoefficient (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
      with [.eqRefl Z,.eqRefl q,(eq_add_of_le hN).eqSymm,.eqRefl p,.eqRefl A,.eqRefl j]
  exact norm_from_distance_same (le_refl one)
    (distance_congr align (.eqRefl _) (.eqRefl _) (pw_zero two) cost) initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorQuarterCoefficientBound
