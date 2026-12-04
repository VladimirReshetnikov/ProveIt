import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealEulerDifference

/-! The actual pole-corrected Taylor row compared with the original finite Euler head. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEuler

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qmul qadd)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open PrincipalPoleContourGuards (pole)
open PrincipalRightEulerCutoff (rowBudget)
open PrincipalRightEulerRectangular (originalProduct)
open PrincipalRightLiteralDifference (scheduled_corrected_row_against_unit_prefix)
open PrincipalRightLiteralPrefix
  (sourcePhaseClock sourceWeightClock phase_clock_le_source clock_le_anchor_floor
    source_phase_at_least_seven literal_adjacent_against_normalized)
open PrincipalRightRealEulerDifference (real_prefix_euler)
open PrincipalRightRealWeightDifference (weightFloor)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalRightUnitPrefix (cutoff pole_difference)
open PrincipalTaylorCommonRowError (rawHead subst_rawHead)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedEulerCutoffClock (clock_accepts_floor cutoffClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both Taylor queries, their common ordinate, and the real step are
exactly those of the original right strip. The only chosen approximation
parameters are the retained finite cutoff and its common observation clock. -/
theorem scheduled_corrected_row_against_euler (q J L S H j r p Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) S)
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let B := binaryLength X
    let K := cutoffClock X (weightFloor p one S) p j (S*H) S
    let z := centeredVertex J S H (two*S) j
    let w := centeredVertex J S H (succ (two*S)) j
    let A := evaluate (source q J (succ (reportSplitStage q J L))) z
    let D := num 16*resolutionT q L (J+num 8)
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let C := num 65*U+(X*num 4)*Q
    let prefixError := S*(two*C+(X*num 18)*Q)
    let F := (num 256*Y)*(unit p*unit p)
    let eulerError := (num 6*(B*B)*unit p+num 174*(S*S)*(X*X))*F+
      ((num 867*B)*(unit p*unit p)+(X*rowBudget X B p p)*(num 256*Y))*(S*unit p)
    let eulerDen := (S*unit p)*F
    let modelDen := (Q*U)*eulerDen
    let modelError := prefixError*eulerDen+eulerError*(Q*U)
    let sourceError := (num 8*(derivativeCap q J*outerNumerator J))*D+num 288*anchor J*(S*S)
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (qmul (reciprocal A) (qmul (qsub w (pole J))
        (qnegative (originalProduct q p K p j (S*H) S X))))
      (sourceError*modelDen+((num 16*anchor J)*modelError)*(S*D)) ((S*D)*modelDen) := by
  intro X B K z w A D U Q C prefixError F eulerError eulerDen modelDen modelError sourceError
  let i := two*S
  let P := anchor J
  let f := qsub w (pole J)
  let floor := weightFloor p one S
  have hFloor := clock_accepts_floor (Γ := Γ) X floor p j (S*H) S
  have hp := le_trans (phase_clock_le_source q J L S hS) hClock
  have p7 := le_trans (source_phase_at_least_seven q J L hq) hp
  have hCommon := le_trans hClock (le_trans (clock_le_anchor_floor p S) hFloor)
  have hX₁ := Common.one_le_succ (Γ := Γ) r
  have prefixNear := literal_adjacent_against_normalized q J L S H j X K p hq hS hX₁ hX hp hCommon hFloor
  have hpU := unit_positive (Γ := Γ) p
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 255)) hY) (positive_product _ _ hpU hpU)
  have hEuler : Γ ⊢[PRAAx] le one eulerDen := positive_product _ _ (positive_product _ _ hS hpU) hF
  have hPrefix : Γ ⊢[PRAAx] le one (Q*U) := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 63)) hX₁) (unit_positive _)
  have hModel : Γ ⊢[PRAAx] le one modelDen := positive_product _ _ hPrefix hEuler
  have read : Γ ⊢[PRAAx] rawHead X q K p (two*(one*S)+one) (one*S) j (S*H) S ≐
      rawHead X q K p (i+one) S j (S*H) S := by
    have e := one_mul (Γ := Γ) S
    ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl X,.eqRefl q,.eqRefl K,.eqRefl p,congrAdd (congrMul (.eqRefl two) e) (.eqRefl one),
        e,.eqRefl j,.eqRefl (S*H),.eqRefl S]
  have euler := distance_congr (qmul_congr (.eqRefl _) (qsub_congr read (.eqRefl _))) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (real_prefix_euler q p one S j (S*H) S r Y hq p7 (le_refl one) hS hS hB hY hYY)
  have model := distance_triangle _ _ _ prefixError (Q*U) eulerError eulerDen hPrefix hEuler prefixNear euler
  have hiNext : Γ ⊢[PRAAx] le (succ i) (num 4*S) := by
    have h := mul_le_mul_right two hS
    dsimp only [i]
    ipra_le sl h+sl (zero_le one)
  have hi := le_trans (le_succ_self i) hiNext
  have base := strip_evaluator_data q J L S H i j hq hL hS (le_refl i) hi hj hH
  have adj := strip_evaluator_data q J L S H (succ i) j hq hL hS (le_succ_self i) hiNext hj hH
  have aff := bounded_sum_same (radiusPoint (monus P one) one) w (monus P one) P one (le_refl one)
    (radius_bounded (monus P one) one (le_refl one)) adj.andE₂.andE₁
  have hf : Γ ⊢[PRAAx] bounded f (two*P) one :=
    bound_congr (pole_difference J w).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right P (Common.monus_le_self P one))) aff)
  have inv := inverse_bound A one (num 8) (le_refl one) (Common.one_le_succ (num 7)) base.andE₂.andE₂.andE₁
  have lifted := distance_congr (.eqRefl _) (.eqRefl _)
    (show Γ ⊢[PRAAx] num 8*(two*P*modelError) ≐ (num 16*P)*modelError by ipra_ring) (.eqRefl _)
    (distance_mul_left_one hModel inv (distance_mul_left_one hModel hf model))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  exact distance_triangle _ _ _ sourceError (S*D) ((num 16*P)*modelError) modelDen
    (positive_product _ _ hS hD) hModel (scheduled_corrected_row_against_unit_prefix q J L S H j hq hL hS hj hH) lifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralEuler
