import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerRows

/-! Cancel the extra principal prefix and pole factors in the finite Euler model. -/

set_option autoImplicit false
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBareEuler

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianInverseBinomialRows (negative_product)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bounded_negative bound_congr reciprocal qone)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalPoleContourGuards (pole)
open PrincipalRawRightStripReport (pole_multiplier_lower)
open PrincipalRightEulerRectangular (eulerHead euler_head_bound)
open PrincipalRightLiteralEulerRows (modelValue subst_eulerHead)
open PrincipalRightLiteralPrefix
  (literal_anchor_against_normalized sourcePhaseClock sourceWeightClock source_phase_at_least_seven
    phase_clock_le_source clock_le_anchor_floor)
open PrincipalRightRawDifference (adjacent_increment)
open PrincipalRightRealWeightDifference (weightFloor subst_weightFloor)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUnitPrefix (cutoff pole_difference scheduled_value_divided_against_unit)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedEulerCutoffClock (clock_accepts_floor cutoffClock subst_cutoffClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The de-regularized prefix cancels the source value and the base
pole factor. Moving the pole factor by one real step adds one mesh error. -/
theorem pole_factor_near_one (A F G V B M N D S : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] lower A one B) (hF : Γ ⊢[PRAAx] lower F one one)
    (hG : Γ ⊢[PRAAx] bounded G M one)
    (hStep : Γ ⊢[PRAAx] distanceBounded G F one S)
    (hPrefix : Γ ⊢[PRAAx] distanceBounded V (qmul (reciprocal F) A) N D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal A) (qmul G V)) qone
      ((B*(M*N))*S+D) (D*S) := by
  let R := reciprocal A
  let P := reciprocal F
  let E := qmul G P
  have aInverse := (qmul_commutative R A).eqTrans (reciprocal_identity_of_lower A one B (le_refl one) hB hA)
  have fInverse := reciprocal_identity_of_lower F one one (le_refl one) (le_refl one) hF
  have cancel : Γ ⊢[PRAAx] qmul R (qmul G (qmul P A)) ≐ E :=
    (qmul_congr (.eqRefl R) ((qmul_congr (.eqRefl G) (qmul_commutative P A)).eqTrans
      (commute_nested G A P))).eqTrans (qmul_roundtrip R A E aInverse (qmul_canonical G P))
  have prefixError := distance_congr (.eqRefl _) cancel (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD (inverse_bound A one B (le_refl one) hB hA) (distance_mul_left_one hD hG hPrefix))
  have step := distance_congr (qmul_commutative P G) ((qmul_commutative P F).eqTrans fInverse)
    (one_mul _) (.eqRefl _) (distance_mul_left_one hS (inverse_bound F one one (le_refl one) (le_refl one) hF) hStep)
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrAdd (.eqRefl _) (one_mul D)) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ hD hS prefixError step)

/-- The bare signed Euler head, with the same cutoff, phase, and computed
observation clock as the finite principal Taylor model. -/
def bareValue (q S H X p j : PTm n) : PTm n :=
  let K := cutoffClock X (weightFloor p one S) p j (S*H) S
  qnegative (eulerHead q p K p j (S*H) S X)

ipra_subst bareValue [subst_eulerHead,subst_cutoffClock,subst_weightFloor,one,PTm.subst_succ,PTm.subst_zero]

/-- The literal finite model can be replaced by its bare principal
Euler head, charging the original Taylor value error and the real step. -/
theorem model_row_against_bare (q J L S H j X p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p) :
    let C := source q J (succ (reportSplitStage q J L))
    let D := num 16*resolutionT q L (J+num 8)
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let E := num 65*U+(X*num 4)*Q+(X*num 18)*Q
    let Vden := D*(Q*U)
    let Verr := num 9*(Q*U)+E*D
    Γ ⊢[PRAAx] distanceBounded (modelValue q J C S H X p j) (bareValue q S H X p j)
      ((num 34*binaryLength X)*(((num 16*anchor J)*Verr)*S+Vden))
      (num 16*(Vden*S)) := by
  intro C D U Q E Vden Verr
  let i := two*S
  let z := centeredVertex J S H i j
  let w := centeredVertex J S H (succ i) j
  let A := evaluate C z
  let P := anchor J
  let F := qsub z (pole J)
  let G := qsub w (pole J)
  let T := weightFloor p one S
  let K := cutoffClock X T p j (S*H) S
  let V := rawHead X q K p two one j (S*H) S
  let Y := eulerHead q p K p j (S*H) S X
  let R := reciprocal A
  let Z := qnegative Y
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hQ : Γ ⊢[PRAAx] le one (Q*U) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 63)) hX) (unit_positive _)
  have hV := positive_product _ _ hD hQ
  have hiNext : Γ ⊢[PRAAx] le (succ i) (num 4*S) := by
    have h := mul_le_mul_right two hS
    dsimp only [i]
    ipra_le sl h+sl (zero_le one)
  have hi := le_trans (le_succ_self i) hiNext
  have base := strip_evaluator_data q J L S H i j hq hL hS (le_refl i) hi hj hH
  have adj := strip_evaluator_data q J L S H (succ i) j hq hL hS (le_succ_self i) hiNext hj hH
  have hF := lower_congr (pole_difference J z).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_multiplier_lower J S H i j hS (le_refl i))
  have aff := bounded_sum_same (radiusPoint (monus P one) one) w (monus P one) P one (le_refl one)
    (radius_bounded (monus P one) one (le_refl one)) adj.andE₂.andE₁
  have hG : Γ ⊢[PRAAx] bounded G (two*P) one :=
    bound_congr (pole_difference J w).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right P (Common.monus_le_self P one))) aff)
  have stepRead : Γ ⊢[PRAAx] qsub G F ≐ radiusPoint one S :=
    (sum_difference_cancel_right w z (qnegative (pole J))).eqTrans (adjacent_increment J S H i j hS)
  have step : Γ ⊢[PRAAx] distanceBounded G F one S :=
    bound_congr stepRead.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one S hS)
  have later := le_trans (phase_clock_le_source q J L S hS) hClock
  have floor := clock_accepts_floor (Γ := Γ) X T p j (S*H) S
  have sourcePaid := le_trans hClock (le_trans (clock_le_anchor_floor p S) floor)
  have read := scheduled_value_divided_against_unit q J L S H i j hq hL hS (le_refl i) hi hj hH
  have align := literal_anchor_against_normalized q J L S H j X K p hq hS hX hcut later sourcePaid floor
  have prefixError : Γ ⊢[PRAAx] distanceBounded V (qmul (reciprocal F) A) Verr Vden :=
    distance_symmetric _ _ _ _ hV (distance_triangle _ _ _ _ _ _ _ hD hQ read align)
  have near := pole_factor_near_one A F G V (num 8) (two*P) Verr Vden S
    (Common.one_le_succ (num 7)) hV hS base.andE₂.andE₂.andE₁ hF hG step prefixError
  have h16 := Common.one_le_succ (Γ := Γ) (num 15)
  have p7 := le_trans (source_phase_at_least_seven q J L hq) later
  have cap := bounded_negative _ _ _ h16
    (euler_head_bound q p K p j (S*H) S X (binaryLength X) hX p7 hS (binary_length_correct X).andE₁)
  have bare : Γ ⊢[PRAAx] qmul Z qone ≐ Z :=
    qmul_one_right Z (GaussianRationalMetric.qnegative_canonical Y)
  have move : Γ ⊢[PRAAx] modelValue q J C S H X p j ≐ qmul Z (qmul R (qmul G V)) :=
    (qmul_congr (.eqRefl R) ((qmul_congr (.eqRefl G) (negative_product Y V)).eqTrans
      (commute_nested G Z V))).eqTrans (commute_nested R Z (qmul G V))
  have err : Γ ⊢[PRAAx] (num 34*binaryLength X)*((num 8*(two*P*Verr))*S+Vden) ≐
      (num 34*binaryLength X)*(((num 16*P)*Verr)*S+Vden) := by ipra_ring
  exact distance_congr move.eqSymm bare err (.eqRefl _)
    (distance_mul_left h16 (positive_product _ _ hV hS) cap near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBareEuler
