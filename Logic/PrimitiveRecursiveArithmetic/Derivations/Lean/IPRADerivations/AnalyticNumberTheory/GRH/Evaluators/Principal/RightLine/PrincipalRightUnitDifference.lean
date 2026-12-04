import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative

/-! The corrected principal logarithmic derivative is approximated by the adjacent difference of the de-regularized values. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitDifference

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical canonical_pair evaluate qadd qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero product_difference)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrincipalPoleContourGuards (pole)
open PrincipalRawRightStripReport (pole_multiplier_lower)
open PrincipalRightRawDifference (adjacentQuotient adjacent_increment)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator scheduled_adjacent_derivative_error)
open PrincipalRightUnitPrefix (pole_difference)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dividePole (J z A : PTm n) : PTm n := qmul (reciprocal (qsub z (pole J))) A

private theorem pole_lower (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le (two*S) i) :
    Γ ⊢[PRAAx] lower (qsub (centeredVertex J S H i j) (pole J)) one one :=
  lower_congr (pole_difference J (centeredVertex J S H i j)).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_multiplier_lower J S H i j hS hi)

private theorem normalized_product (J z X : PTm n)
    (h : Γ ⊢[PRAAx] lower (qsub z (pole J)) one one) (hx : Γ ⊢[PRAAx] canonical X) :
    Γ ⊢[PRAAx] qmul (qsub z (pole J)) (dividePole J z X) ≐ X :=
  qmul_roundtrip _ _ _ (reciprocal_identity_of_lower _ one one (le_refl one) (le_refl one) h) hx

private theorem correct_quotient (A D M B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] lower A one B) :
    Γ ⊢[PRAAx] qmul (reciprocal A) (qsub D (qmul (reciprocal M) A)) ≐
      qsub (qmul D (reciprocal A)) (reciprocal M) := by
  have inverse := (qmul_commutative (reciprocal A) A).eqTrans
    (reciprocal_identity_of_lower A one B (le_refl one) hB hA)
  have cancel : Γ ⊢[PRAAx] qmul (reciprocal A) (qmul (reciprocal M) A) ≐ reciprocal M :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      (qmul_roundtrip _ _ _ inverse (reciprocal_canonical _))
  exact (scalar_scaled_difference (reciprocal A) D (qmul (reciprocal M) A)).eqSymm.eqTrans
    (qsub_congr (qmul_commutative _ _) cancel)

/-- The adjacent real queries on the original right strip give an exact
product rule for the two values after removing the pole factor. -/
theorem adjacent_difference_divided (J S H i j A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le (two*S) i)
    (hA : Γ ⊢[PRAAx] canonical A) (hB : Γ ⊢[PRAAx] canonical B) :
    let z := centeredVertex J S H i j
    let w := centeredVertex J S H (succ i) j
    let X := dividePole J z A
    let Y := dividePole J w B
    Γ ⊢[PRAAx] qsub (adjacentQuotient A B S) X ≐
      qmul (qsub w (pole J)) (adjacentQuotient X Y S) := by
  intro z w X Y
  let u := qsub z (pole J)
  let v := qsub w (pole J)
  let W := radiusPoint S one
  let d := qsub Y X
  let r := radiusPoint one S
  have he := (sum_difference_cancel_right w z (GaussianRationalMetric.qnegative (pole J))).eqTrans
    (adjacent_increment J S H i j hS)
  have diff : Γ ⊢[PRAAx] qsub B A ≐ qadd (qmul d v) (qmul X r) := by
    have az := normalized_product J z A (pole_lower J S H i j hS hi) hA
    have bw := normalized_product J w B (pole_lower J S H (succ i) j hS (le_trans hi (le_succ_self i))) hB
    exact (qsub_congr (bw.eqSymm.eqTrans (qmul_commutative v Y))
      (az.eqSymm.eqTrans (qmul_commutative u X))).eqTrans
      ((product_difference Y X v u).eqTrans (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl X) he)))
  have first : Γ ⊢[PRAAx] qmul W (qmul d v) ≐ qmul v (adjacentQuotient X Y S) :=
    (qmul_associative W d v).eqSymm.eqTrans (qmul_commutative (qmul W d) v)
  have second : Γ ⊢[PRAAx] qmul W (qmul X r) ≐ X :=
    (qmul_congr (.eqRefl W) (qmul_commutative X r)).eqTrans
      ((qmul_associative W r X).eqSymm.eqTrans
        ((qmul_congr (inverse_radius one S (le_refl one) hS) (.eqRefl X)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _)))))
  have expanded : Γ ⊢[PRAAx] adjacentQuotient A B S ≐ qadd (qmul v (adjacentQuotient X Y S)) X :=
    (qmul_congr (.eqRefl W) diff).eqTrans ((qmul_add W (qmul d v) (qmul X r)).eqTrans
      (qadd_congr first second))
  have swapped := expanded.eqTrans (GaussianReciprocalHorner.qadd_commutative (qmul v (adjacentQuotient X Y S)) X)
  exact (qsub_congr swapped (.eqRefl X)).eqTrans
    (qadd_sub_cancel X _ (GaussianRationalHorner.qmul_canonical _ _))

/-- The exact de-regularized adjacent difference recovers the original
pole-corrected scheduled quotient with the uniform mesh error. -/
theorem scheduled_corrected_row_from_adjacent (q J L S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let k := succ (reportSplitStage q J L)
    let z := centeredVertex J S H (two*S) j
    let w := centeredVertex J S H (succ (two*S)) j
    let A := evaluate (source q J k) z
    let B := evaluate (source q J k) w
    let X := dividePole J z A
    let Y := dividePole J w B
    Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal A) (qmul (qsub w (pole J)) (adjacentQuotient X Y S)))
      (scheduledPrincipalRow q J L z) (num 8*(derivativeCap q J*outerNumerator J)) S := by
  intro k z w A B X Y
  let i := two*S
  let D := GaussianRationalHornerDerivative.evaluate (source q J k) z
  have hright : Γ ⊢[PRAAx] le (succ i) (num 4*S) := by
    have h := mul_le_mul_right two hS
    dsimp only [i]
    ipra_le sl h+sl (zero_le one)
  have hleft : Γ ⊢[PRAAx] le S (two*i) := by
    dsimp only [i]
    ipra_le 3*sl (zero_le S)
  have hleft' : Γ ⊢[PRAAx] le S (two*succ i) :=
    le_trans hleft (mul_le_mul_left two (le_succ_self i))
  have hj' : Γ ⊢[PRAAx] le j (two*(H*S)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj
  have hz := centered_vertex_three_eighths_gap J S H i j hS hleft
    (le_trans (le_succ_self i) hright) hj' hH
  have hw := centered_vertex_three_eighths_gap J S H (succ i) j hS hleft' hright hj' hH
  have cz : Γ ⊢[PRAAx] canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have hA : Γ ⊢[PRAAx] lower A one (num 8) :=
    (strip_evaluator_data q J L S H i j hq hL hS (le_refl i)
      (le_trans (le_succ_self i) hright) hj hH).andE₂.andE₂.andE₁
  have cA : Γ ⊢[PRAAx] canonical A := GaussianRationalHorner.horner_canonical _ _ _
  have cB : Γ ⊢[PRAAx] canonical B := GaussianRationalHorner.horner_canonical _ _ _
  have finite := adjacent_difference_divided J S H i j A B hS (le_refl i) cA cB
  have approx := scheduled_adjacent_derivative_error q J k z w S hq hS hz hw cz cw
    (adjacent_increment J S H i j hS)
  have inv := inverse_bound A one (num 8) (le_refl one) (Common.one_le_succ (num 7)) hA
  have near := distance_difference_same _ X _ X _ zero S hS approx (distance_refl_zero X S hS)
  exact distance_congr (qmul_congr (.eqRefl _) finite)
    (correct_quotient A D (qsub z (pole J)) (num 8) (Common.one_le_succ (num 7)) hA)
    (by ipra_ring) (.eqRefl _) (distance_mul_left_one hS inv near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitDifference
