import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! Clear a Gaussian distance between two positive-axis points into the
two integer comparisons on their shared original denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianRadiusIntegerGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_represents radius_numerator_norm)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (positive_product ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded qsub bounded bounded_iff)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qsub_add_cancel)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bound_to_cleared (a F E D : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (radiusPoint a F) E D) : Γ ⊢[PRAAx] le (D*a) (E*F) := by
  have w := (bounded_iff (radiusPoint a F) (radiusNumerator a) F E D hF hD (radius_represents a F hF)).iffMp h
  have lhs : Γ ⊢[PRAAx] (D*a)*(D*a) ≐ (D*D)*(a*a) := by ipra_ring
  have rhs : Γ ⊢[PRAAx] (E*E)*(F*F) ≐ (E*F)*(E*F) := by ipra_ring
  have square : Γ ⊢[PRAAx] le ((D*a)*(D*a)) ((E*F)*(E*F)) :=
    le_congr (lhs.eqTrans (congrMul (.eqRefl (D*D)) (radius_numerator_norm a).eqSymm)).eqSymm rhs w
  exact Common.le_of_sq_le square

/-- A distance bound at the original positive denominator controls the
forward integer difference, with no square roots or rounding. -/
theorem radius_distance_monus (a b F E D : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint a F) (radiusPoint b F) E D) :
    Γ ⊢[PRAAx] le (D*monus a b) (E*F) := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr ((congrMul (.eqRefl D) Prf.hyp0).eqTrans (mul_zero D)).eqSymm (.eqRefl _) (zero_le _)
  · let Δ := le b a :: Γ
    let v := monus a b
    have read : Δ ⊢[PRAAx] a ≐ v+b := (eq_add_of_le Prf.hyp0).eqTrans (add_comm _ _)
    have head : Δ ⊢[PRAAx] radiusPoint a F ≐
        GaussianRationalHorner.qadd (radiusPoint v F) (radiusPoint b F) :=
      (radius_congr read (.eqRefl F)).eqTrans (radius_add_same v b F hF.wk).eqSymm
    have diff : Δ ⊢[PRAAx] qsub (radiusPoint a F) (radiusPoint b F) ≐ radiusPoint v F :=
      (qsub_congr head (.eqRefl _)).eqTrans (qsub_add_cancel _ _ (ofGaussian_canonical _ _ hF.wk))
    exact bound_to_cleared v F E D hF.wk hD.wk (bound_congr diff (.eqRefl _) (.eqRefl _) h.wk)

private theorem paid_direction (a b C F E D T : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*a) F) (radiusPoint (C*b) F) E D)
    (pay : Γ ⊢[PRAAx] le (E*F) (D*(C*T))) : Γ ⊢[PRAAx] le a (b+T) := by
  have gap := le_trans (radius_distance_monus (C*a) (C*b) F E D hF hD h) pay
  have lhs : Γ ⊢[PRAAx] le (D*(C*a)) (D*(C*b+monus (C*a) (C*b))) :=
    mul_le_mul_left D (Common.le_add_monus (C*a) (C*b))
  have exactRhs : Γ ⊢[PRAAx] le (D*(C*a)) (D*(C*b)+D*(C*T)) :=
    le_trans (le_congr (.eqRefl _) (mul_add D _ _) lhs) (add_le_add_left (D*(C*b)) gap)
  have factored : Γ ⊢[PRAAx] le ((D*C)*a) ((D*C)*(b+T)) :=
    le_congr (by ipra_ring) (by ipra_ring) exactRhs
  exact mul_le_cancel_at (Common.pos_of_one_le (positive_product D C hD hC)) factored

/-- The common positive multiplicity and denominator cancel from a
paid distance bound, giving exactly the two signed natural inequalities. -/
theorem scaled_radius_gap (a b C F E D T : PTm n) (hC : Γ ⊢[PRAAx] le one C)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*a) F) (radiusPoint (C*b) F) E D)
    (pay : Γ ⊢[PRAAx] le (E*F) (D*(C*T))) :
    Γ ⊢[PRAAx] le a (b+T) ⋏ le b (a+T) :=
  .andI (paid_direction a b C F E D T hC hF hD h pay)
    (paid_direction b a C F E D T hC hF hD (distance_symmetric _ _ _ _ hD h) pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianRadiusIntegerGap
