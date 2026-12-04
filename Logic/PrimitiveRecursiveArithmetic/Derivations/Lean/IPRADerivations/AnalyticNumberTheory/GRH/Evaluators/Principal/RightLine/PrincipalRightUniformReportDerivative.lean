import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformReportValues
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! A fixed real difference step makes derivative retiming independent of the
original selected contour's ordinate denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open CountedDiskPrincipalBoundaryGeometry (center_radius)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_bounded)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul qzero canonical canonical_pair qadd_canonical positive_product evaluate)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right qadd_sub_cancel)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator scheduled_adjacent_derivative_error)
open PrincipalRightUniformReportValues (uniform_chart_values valueStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorBudgets (anchor_at_least_1024)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def derivativeWeight (q J : PTm n) : PTm n := derivativeCap q J*outerNumerator J
private def stepDenominator (q J r : PTm n) : PTm n := unit (r+binaryLength (derivativeWeight q J)+two)
private def valuePrecision (r T : PTm n) : PTm n := r+binaryLength (num 4*T)+one

/-- The uniform derivative stage can be paid before a right mesh is chosen. -/
def derivativeStage (q J r H : PTm n) : PTm n := valueStage q J (valuePrecision r (stepDenominator q J r)) H

ipra_subst derivativeStage [valuePrecision,stepDenominator,derivativeWeight,PrincipalRightUniformReportValues.subst_valueStage,
  derivativeCap,outerNumerator,innerNumerator,PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap,
  QuarticTaylorCoefficientProgram.subst_anchor,GaussianRootSchedule.subst_binaryLength,two]

private theorem reserve (A r c : PTm n) :
    Γ ⊢[PRAAx] le (A*unit r*unit c) (unit (r+binaryLength A+c)) := by
  have h := mul_le_mul_right (unit r*unit c) (binary_length_correct (Γ := Γ) A).andE₁
  have e := (pw_add (Γ := Γ) two (r+binaryLength A) c).eqTrans
    (congrMul (pw_add two r (binaryLength A)) (.eqRefl _))
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx]
    unit (binaryLength A)*(unit r*unit c) ≐ unit r*unit (binaryLength A)*unit c).eqTrans e.eqSymm) h

private theorem inner_payment (J : PTm n) : Γ ⊢[PRAAx]
    le ((num 16*monus (anchor J) two+one+num 16)*num 8) (innerNumerator J*num 16) := by
  let A := anchor J
  let S := monus A two
  let I := innerNumerator J
  have hA : Γ ⊢[PRAAx] le two A := le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) (anchor_at_least_1024 J)
  have small : Γ ⊢[PRAAx] le (num 3) (num 16) := le_of_eq_add (d := num 13) (by ipra_ring)
  have medium : Γ ⊢[PRAAx] le (num 16) (num 8*A) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 8) hA)
  have hI := le_trans small medium
  have a := natEq (eq_add_of_le hA)
  have b := natEq (eq_add_of_le hI)
  apply le_of_eq_add (d := num 72)
  apply deriveNat
  change Groth.ι (IPRA.Q.mk Γ (I*num 16)) =
    Groth.ι (IPRA.Q.mk Γ (((num 16*S+one+num 16)*num 8)+num 72))
  dsimp only [I,innerNumerator,S,A] at a b ⊢
  ipra_simps
  linear_combination 128*a-16*b

private theorem vertex_canonical (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (vertexCenter J S H j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

/-- The uniform value retiming on the exact right vertex itself. -/
theorem uniform_vertex_values (q J p S H j k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hk : Γ ⊢[PRAAx] le (valueStage q J p H) k) (hl : Γ ⊢[PRAAx] le (valueStage q J p H) l) :
    let z := vertexCenter J S H j
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J l) z) two (unit p) := by
  intro z
  have zeroBound : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one :=
    GaussianMonicResidualRadius.zero_bounded one one (le_refl one)
  have e : Γ ⊢[PRAAx] chartPoint z qzero ≐ z :=
    (qadd_congr (.eqRefl _) (qmul_zero_right circleRadius)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right z (vertex_canonical J S H j hS))
  exact distance_congr (evaluate_congr (.eqRefl _) e) (evaluate_congr (.eqRefl _) e) (.eqRefl _) (.eqRefl _)
    (uniform_chart_values q J p S H j qzero k l hq hS hH hj zeroBound hk hl)

/-- The prescribed original derivatives differ at most by one dyadic
unit, uniformly on the actual right edge once both source levels pay
one threshold depending only on modulus, height, and precision. -/
theorem uniform_right_derivatives (q J r S H j k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hk : Γ ⊢[PRAAx] le (derivativeStage q J r H) k)
    (hl : Γ ⊢[PRAAx] le (derivativeStage q J r H) l) :
    let z := vertexCenter J S H j
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate (source q J k) z)
      (GaussianRationalHornerDerivative.evaluate (source q J l) z) one (unit r) := by
  intro z
  let T := stepDenominator q J r
  let p := valuePrecision r T
  let U := unit p
  let V := derivativeWeight q J
  let B := num 16*monus (anchor J) two+one
  let step := radiusPoint one T
  let w := qadd z step
  let d := radiusPoint (num 8) (num 15*T)
  let C := source q J k
  let D := source q J l
  have hT : Γ ⊢[PRAAx] le one T := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hd : Γ ⊢[PRAAx] le one (num 15*T) := positive_product _ _ h15 hT
  have dBound : Γ ⊢[PRAAx] bounded d one one := by
    apply bounded_radius_mono _ _ _ _ _ hd (le_refl one) ?_ (radius_bounded _ _ hd)
    exact le_congr (Common.mul_one_right _) (one_mul _).eqSymm
      (le_trans (le_of_eq_add (d := num 7) (by ipra_ring))
        (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 15) hT)))
  have dRead : Γ ⊢[PRAAx] qmul circleRadius d ≐ step :=
    (radius_multiply (num 15) (num 8) (num 8) (num 15*T) h8 hd).eqTrans
      ((radius_congr (by ipra_ring) (by ipra_ring)).eqTrans
        (radius_rescale one T (num 120) hT (Common.one_le_succ (num 119))))
  have centerCan : Γ ⊢[PRAAx] canonical z := vertex_canonical J S H j hS
  have eStep : Γ ⊢[PRAAx] chartPoint z d ≐ w := qadd_congr (.eqRefl _) dRead
  have zClose : Γ ⊢[PRAAx] distanceBounded (evaluate C z) (evaluate D z) two U :=
    uniform_vertex_values q J p S H j k l hq hS hH hj hk hl
  have wClose : Γ ⊢[PRAAx] distanceBounded (evaluate C w) (evaluate D w) two U :=
    distance_congr (evaluate_congr (.eqRefl _) eStep) (evaluate_congr (.eqRefl _) eStep) (.eqRefl _) (.eqRefl _)
      (uniform_chart_values q J p S H j d k l hq hS hH hj dBound hk hl)
  have z₀ : Γ ⊢[PRAAx] bounded z B (num 16) := center_radius J S H j hS hH hj
  have zInner : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8) :=
    bounded_radius_mono _ _ _ _ _ h16 h8
      (le_trans (mul_le_mul_right (num 8) (le_add_right B (num 16))) (inner_payment J)) z₀
  have step₁ : Γ ⊢[PRAAx] bounded step (num 16) (num 16) :=
    bounded_radius_mono _ _ _ _ _ hT h16
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 16) hT)) (radius_bounded one T hT)
  have wInner : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8) :=
    bounded_radius_mono _ _ _ _ _ h16 h8 (inner_payment J)
      (bounded_sum_same _ _ _ _ _ h16 z₀ step₁)
  have stepRead : Γ ⊢[PRAAx] qsub w z ≐ step :=
    qadd_sub_cancel z step (GaussianRationalHorner.ofGaussian_canonical _ _ hT)
  have kErr : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (evaluate C z) (evaluate C w) T)
      (GaussianRationalHornerDerivative.evaluate C z) V T :=
    scheduled_adjacent_derivative_error q J k z w T hq hT zInner wInner centerCan (qadd_canonical _ _) stepRead
  have lErr : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (evaluate D z) (evaluate D w) T)
      (GaussianRationalHornerDerivative.evaluate D z) V T :=
    scheduled_adjacent_derivative_error q J l z w T hq hT zInner wInner centerCan (qadd_canonical _ _) stepRead
  have diff := distance_difference_same (evaluate C w) (evaluate C z) (evaluate D w) (evaluate D z)
    two two U hU wClose zClose
  have quot := distance_mul_left_one hU (radius_bounded T one (le_refl one)) diff
  have mid : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (evaluate C z) (evaluate C w) T)
      (adjacentQuotient (evaluate D z) (evaluate D w) T) (num 4*T*T) (T*U) :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (show Γ ⊢[PRAAx] (T*(two+two))*T ≐ num 4*T*T by ipra_ring) (mul_comm U T)
      (distance_radius_scale hU hT quot)
  have den := positive_product T U hT hU
  have left := distance_radius_scale hT hU (distance_symmetric _ _ _ _ hT kErr)
  have right := distance_radius_scale hT hU lErr
  have total := distance_triangle_same _ _ _ (V*U+num 4*T*T) (V*U) (T*U) den
    (distance_triangle_same _ _ _ (V*U) (num 4*T*T) (T*U) den left mid) right
  have meshPay : Γ ⊢[PRAAx] le (num 4*V*unit r) T :=
    le_congr ((congrMul (.eqRefl (V*unit r)) (pw_numeral 2 2)).eqTrans (by ipra_ring))
      (.eqRefl T) (reserve V r two)
  have valuePay : Γ ⊢[PRAAx] le (num 8*T*unit r) U :=
    le_congr ((congrMul (.eqRefl (num 4*T*unit r)) (pw_one two)).eqTrans (by ipra_ring))
      (.eqRefl U) (reserve (num 4*T) r one)
  have twice : Γ ⊢[PRAAx] le (two*((V*U+num 4*T*T+V*U)*unit r)) (two*(one*(T*U))) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right U meshPay) (mul_le_mul_right T valuePay))
  exact distance_radius_mono _ _ _ _ _ _ den (unit_positive r)
    (Common.mul_cancel_le Common.one_le_two twice) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportDerivative
