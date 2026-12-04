import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitDifference

/-! The original pole-corrected right quotient is controlled by the literal principal Dirichlet prefix at two adjacent queries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralDifference

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (inverse_bound lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrincipalPoleContourGuards (pole)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalRightUnitDifference (dividePole scheduled_corrected_row_from_adjacent)
open PrincipalRightUnitPrefix (pole_difference scheduled_value_divided_against_unit unitPrefix)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This finite comparison uses the original source denominator, the
same pole, and the actual unit-character prefix at each real query. -/
theorem scheduled_corrected_row_against_unit_prefix (q J L S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let k := succ (reportSplitStage q J L)
    let i := two*S
    let z := centeredVertex J S H i j
    let w := centeredVertex J S H (succ i) j
    let A := evaluate (source q J k) z
    let D := num 16*resolutionT q L (J+num 8)
    let U := unitPrefix q J L S H i j
    let V := unitPrefix q J L S H (succ i) j
    let M := (num 8*(derivativeCap q J*outerNumerator J))*D
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (qmul (reciprocal A) (qmul (qsub w (pole J)) (adjacentQuotient U V S)))
      (M+num 288*anchor J*(S*S)) (S*D) := by
  intro k i z w A D U V M
  let P := anchor J
  let f := qsub w (pole J)
  let B := evaluate (source q J k) w
  let X := dividePole J z A
  let Y := dividePole J w B
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hiNext : Γ ⊢[PRAAx] le (succ i) (num 4*S) := by
    have h := mul_le_mul_right two hS
    dsimp only [i]
    ipra_le sl h+sl (zero_le one)
  have hi := le_trans (le_succ_self i) hiNext
  have base := strip_evaluator_data q J L S H i j hq hL hS (le_refl i) hi hj hH
  have adj := strip_evaluator_data q J L S H (succ i) j hq hL hS (le_succ_self i) hiNext hj hH
  have nearX : Γ ⊢[PRAAx] distanceBounded X U (num 9) D :=
    scheduled_value_divided_against_unit q J L S H i j hq hL hS (le_refl i) hi hj hH
  have nearY : Γ ⊢[PRAAx] distanceBounded Y V (num 9) D :=
    scheduled_value_divided_against_unit q J L S H (succ i) j hq hL hS (le_succ_self i) hiNext hj hH
  have dist := distance_difference_same Y X V U (num 9) (num 9) D hD nearY nearX
  have diff := distance_mul_left_one hD (radius_bounded S one (le_refl one)) dist
  have aff := bounded_sum_same (radiusPoint (monus P one) one) w (monus P one) P one (le_refl one)
    (radius_bounded (monus P one) one (le_refl one)) adj.andE₂.andE₁
  have hf : Γ ⊢[PRAAx] bounded f (two*P) one :=
    bound_congr (pole_difference J w).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right P (Common.monus_le_self P one))) aff)
  have inv := inverse_bound A one (num 8) (le_refl one) (Common.one_le_succ (num 7)) base.andE₂.andE₂.andE₁
  have sample : Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal A) (qmul f (adjacentQuotient X Y S)))
      (qmul (reciprocal A) (qmul f (adjacentQuotient U V S)))
      (num 288*P*(S*S)) (S*D) := by
    have scaled := distance_radius_scale hD hS (distance_mul_left_one hD inv (distance_mul_left_one hD hf diff))
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (mul_comm D S) scaled
  have mesh := scheduled_corrected_row_from_adjacent q J L S H j hq hL hS hj hH
  exact distance_triangle_same _ _ _ M (num 288*P*(S*S)) (S*D) (positive_product _ _ hS hD)
    (distance_radius_scale hS hD (distance_symmetric _ _ _ _ hS mesh)) sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralDifference
