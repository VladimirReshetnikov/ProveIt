import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! Adjacent changes of the unrestricted pole-corrected raw prefix
are controlled by the first-order relative weight error. -/

set_option autoImplicit false
set_option maxHeartbeats 90000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalZetaBoundaryCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMetric (qnegative qsub distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision
  (qone qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left_one)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_bounded)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNameArithmetic (sum_difference)
open ComplexQuarticAbel (phaseBody)
open ComplexQuarticShellTail (phase_at)
open ComplexQuarticVariation (weightedPhase)
open PrincipalMeanFreePrefix (plainHead baseRegularized regularizingFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem commute_addends (x y z : PTm n) :
    Γ ⊢[PRAAx] qadd x (qadd y z) ≐ qadd (qadd x z) y :=
  (qadd_congr (.eqRefl _) (qadd_commutative y z)).eqTrans (qadd_associative _ _ _).eqSymm

private theorem multiply_sum (x y z : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd x y) z ≐ qadd (qmul x z) (qmul y z) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem right_unit (U : PTm n) (hU : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U) :
    Γ ⊢[PRAAx] qmul qone U ≐ U :=
  (qmul_commutative _ _).eqTrans (qmul_one_right U hU)

/-- The boundary term cancels the leading first-order change in the
unrestricted principal head. The absolute query is the regularizing
factor plus one. -/
theorem adjacent_exact (H K p a b tpos tneg den A z : PTm n) :
    let W := weightedPhase K p a b tpos tneg den
    let s := qadd (regularizingFactor A z) qone
    Γ ⊢[PRAAx] qsub (baseRegularized (succ H) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) ≐
      qadd (qmul s (W (succ H))) (qmul (radiusPoint H one) (qsub (W (succ H)) (W H))) := by
  let C := regularizingFactor A z
  let X := weightedPhase K p a b tpos tneg den H
  let U := weightedPhase K p a b tpos tneg den (succ H)
  let T := radiusPoint H one
  let P := plainHead H K p a b tpos tneg den
  have hU : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := qmul_canonical _ _
  have head : Γ ⊢[PRAAx] plainHead (succ H) K p a b tpos tneg den ≐ qadd P U :=
    (GaussianRationalFiniteSum.sum_succ phaseBody H (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)).eqTrans
      (qadd_congr (.eqRefl P) (phase_at H K p zero a b tpos tneg den))
  have boundary : Γ ⊢[PRAAx] qmul (radiusPoint (succ H) one) U ≐ qadd (qmul T U) U :=
    (qmul_congr ((radius_congr (succ_eq_add_one H) (.eqRefl _)).eqTrans
      (radius_add_same H one one (le_refl one)).eqSymm) (.eqRefl _)).eqTrans
      ((multiply_sum _ _ _).eqTrans (qadd_congr (.eqRefl _) (right_unit U hU)))
  have split : Γ ⊢[PRAAx] qsub (baseRegularized (succ H) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) ≐
      qadd (qmul C U) (qsub (qadd (qmul T U) U) (qmul T X)) :=
    (qsub_congr (qadd_congr ((qmul_congr (.eqRefl C) head).eqTrans (qmul_add _ _ _)) boundary) (.eqRefl _)).eqTrans
      ((sum_difference _ _ _ _).eqTrans (qadd_congr (qadd_sub_cancel _ _ (qmul_canonical _ _)) (.eqRefl _)))
  have diff : Γ ⊢[PRAAx] qsub (qadd (qmul T U) U) (qmul T X) ≐
      qadd (qmul T (qsub U X)) U :=
    (qadd_swap_tail (qmul T U) U (qnegative (qmul T X))).eqTrans
      (qadd_congr (multiplication_difference T U X) (.eqRefl _))
  exact split.eqTrans ((qadd_congr (.eqRefl _) diff).eqTrans
    ((commute_addends _ _ _).eqTrans
      (qadd_congr ((qadd_congr (.eqRefl _) (right_unit U hU).eqSymm).eqTrans (multiply_sum _ _ _).eqSymm) (.eqRefl _))))

def firstOrderRatio (H s : PTm n) : PTm n := qadd qone (qmul (radiusPoint one H) s)

/-- An absolute first-order prediction error for the older weight
controls the adjacent regularized increment after multiplication
by the positive index. -/
theorem adjacent_bound (H K p a b tpos tneg den A z E D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (hr : let W := weightedPhase K p a b tpos tneg den
      let s := qadd (regularizingFactor A z) qone
      Γ ⊢[PRAAx] distanceBounded (qmul (firstOrderRatio H s) (W (succ H))) (W H) E D) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (succ H) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) (H*E) D := by
  let U := weightedPhase K p a b tpos tneg den (succ H)
  let X := weightedPhase K p a b tpos tneg den H
  let s := qadd (regularizingFactor A z) qone
  let I := radiusPoint one H
  let T := radiusPoint H one
  have hU : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := qmul_canonical _ _
  have e : Γ ⊢[PRAAx] qmul (firstOrderRatio H s) U ≐ qadd U (qmul I (qmul s U)) :=
    (multiply_sum _ _ _).eqTrans (qadd_congr (right_unit U hU) (qmul_associative _ _ _))
  have cancel : Γ ⊢[PRAAx] qmul T (qmul I (qmul s U)) ≐ qmul s U :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative _ _).eqTrans
        (inverse_radius H one hH (le_refl one))) (.eqRefl _)).eqTrans (right_unit _ (qmul_canonical _ _)))
  have residual : Γ ⊢[PRAAx] qmul T (qsub (qmul (firstOrderRatio H s) U) X) ≐
      qadd (qmul s U) (qmul T (qsub U X)) :=
    (qmul_congr (.eqRefl _) (qsub_congr e (.eqRefl _))).eqTrans
      ((qmul_congr (.eqRefl _) (qadd_swap_tail U (qmul I (qmul s U)) (qnegative X))).eqTrans
        ((qmul_add _ _ _).eqTrans ((qadd_congr (.eqRefl _) cancel).eqTrans (qadd_commutative _ _))))
  have bound := distance_mul_left_one hD (radius_bounded H one (le_refl one)) hr
  exact bound_congr ((multiplication_difference T _ _).eqTrans (residual.eqTrans
    (adjacent_exact H K p a b tpos tneg den A z).eqSymm)) (.eqRefl _) (.eqRefl _) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalZetaBoundaryCell
