import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronCommonClosureMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSidePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedRowError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra

/-! Assemble the two scalar Perron comparisons with the original
numerator on their identical physical window. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScalarClosureTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterMachinFullTurnName (fullTurnName)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero qadd qmul ofGaussian_canonical canonical_unique represents_congr
  positive_product)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (qone qsub_congr qmul_congr qadd_sub_cancel qmul_zero_right qzero_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_add natural_point_represents)
open GaussianRationalReciprocal (reciprocal)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReconstructionRoots (distance_zero_iff distance_triangle)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_scale)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower)
open GaussianEulerBetaProductValue (natural_point_lower)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_represents)
open ComplexLogarithmRemainder (scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_one im_one)
open RetainedPerronAffinePoleRows (cancel_chart_dilation)
open RetainedPerronClosureResidues (left_numerator_closure_against_difference)
open RetainedPerronClosureTolerance (closureRefinementFloor right_closure_tolerance)
open RetainedPerronClosureTransfer (right_window_from_left_closure right_window_from_right_closure)
open RetainedPerronCommonClosureMesh (commonChartInput commonClosureRefinement common_chart_input_later
  chart_refinement_eq_common)
open RetainedPerronOuterSideSum (horizontalNumeratorCap verticalNumeratorCap
  horizontalNumeratorCapWithDenominator verticalNumeratorCapWithDenominator)
open RetainedPerronOuterSidePayment (outer_sides_marked_height_bound)
open RetainedPerronOuterSideCaps (outerSideRadius closure_numerator_caps closure_numerator_caps_with_denominator)
open RetainedPerronMixedRowError (phaseErrorNumerator phaseErrorDenominator cutoff_window_from_split_numerator)
open RetainedPerronRightNumeratorWindow (rightNumeratorWindow cutoff_window_against_numerator)
open RetainedPerronClosureFold (closureFold rowF closureData)
open RetainedPerronRationalWinding (chartRefinement chartDenominator chartLeft chartPole)
open RetainedPerronWindingSchedule (turnClock rationalRefinementFloor)
open RetainedRectangleSubdivision (rectangle_congr)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer numerator_length)
open RetainedRightPerronRamp (cutoffWindow)
open RetainedRightContourValueTransfer (weightDenominator weight_denominator_positive)
open RetainedPrimePowerEulerName (clock)
open GaussianFactorBudget (power_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_as_radius (a : PTm n) :
    Γ ⊢[PRAAx] naturalPoint a ≐ radiusPoint a one := by
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale a oneCode) (radiusNumerator a) := by
    apply equal_of_values
    all_goals
      simp only [re_scale,im_scale,re_one,im_one,radiusNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ (le_refl one))
    (ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (represents_congr (.eqRefl _) e (.eqRefl _) (natural_point_represents a)) (radius_represents a one (le_refl one))

private theorem positive_part_scale (B N h : PTm n)
    (hNB : Γ ⊢[PRAAx] le N B) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qmul (reciprocal (naturalPoint h)) (qsub (naturalPoint B) (naturalPoint N)) ≐
      radiusPoint (monus B N) h := by
  let a := monus B N
  let v := radiusPoint a h
  let s := naturalPoint h
  let r := reciprocal s
  have add : Γ ⊢[PRAAx] qadd (naturalPoint N) (naturalPoint a) ≐ naturalPoint B :=
    (natural_point_add N a).eqTrans (by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [(eq_add_of_le hNB).eqSymm])
  have d := (qsub_congr add.eqSymm (.eqRefl (naturalPoint N))).eqTrans
    (qadd_sub_cancel (naturalPoint N) (naturalPoint a) (ofGaussian_canonical _ _ (le_refl one)))
  have k : Γ ⊢[PRAAx] qmul s v ≐ naturalPoint a :=
    (qmul_congr (.eqRefl s) (radius_congr (.eqRefl a) (Common.mul_one_right h).eqSymm)).eqTrans
      ((cancel_chart_dilation (radiusNumerator a) one h (le_refl one) hh).eqTrans (natural_as_radius a).eqSymm)
  have inv : Γ ⊢[PRAAx] qmul r s ≐ qone :=
    (qmul_commutative r s).eqTrans
      (reciprocal_identity_of_lower s h one hh (le_refl one) (natural_point_lower h))
  exact (qmul_congr (.eqRefl r) (d.eqTrans k.eqSymm)).eqTrans
    (cancel_nested_product r s v (ofGaussian_canonical _ _ hh) inv)

/-- In the exterior branch the same positive-part target used by
Perron unsmoothing is zero. -/
theorem cutoff_target_zero (B N h z : PTm n)
    (hBN : Γ ⊢[PRAAx] le B N) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qmul z (radiusPoint (monus B N) h) ≐ qzero := by
  have v : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) h ≐ qzero :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hh) qzero_canonical hh
      (radius_represents zero h hh) (GaussianRationalHorner.zero_represents h)
  exact (qmul_congr (.eqRefl z) ((radius_congr hBN (.eqRefl h)).eqTrans v)).eqTrans (qmul_zero_right z)

private theorem closure_refinement_congr (C M S₀ U A A' : PTm n) (left : Bool)
    (h : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] closureFold C M S₀ U A left ≐ closureFold C M S₀ U A' left := by
  have hd := congrMul h (.eqRefl (chartDenominator M S₀ left))
  have hl := congrMul h (.eqRefl (chartLeft M S₀))
  have hu := congrMul h (.eqRefl U)
  unfold closureFold
  exact rectangle_congr (rowF left true) (rowF left false) hl (.eqRefl _)
    (Common.congrPairT (.eqRefl _) (Common.congrPairT hd hu))
    (congrMonus (congrMul (.eqRefl two) hd) hl) (congrMul (.eqRefl two) hu)

private theorem common_payment (C d J M S₀ U H T F : PTm n) (left : Bool)
    (hF : Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T left) F) :
    Γ ⊢[PRAAx] le one (commonClosureRefinement J M S₀ U F) ⋏
      le (closureRefinementFloor C d J M S₀ U H T left) (commonChartInput J M S₀ U F left) := by
  let R := rationalRefinementFloor C J M S₀ U H T left
  let W := RetainedPolynomialContourFold.meshFloor (RetainedPerronRegularChartBuffer.chartRegularBuffer C d M left) (pred d) H T
  let K := commonChartInput J M S₀ U F left
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hFpos := le_trans hR (le_trans (le_add_right R W) hF)
  have hK := le_trans hFpos (common_chart_input_later J M S₀ U F left)
  have hA : Γ ⊢[PRAAx] le one (chartRefinement J M S₀ U K left) :=
    positive_product _ _ hK (positive_product _ _
      (raw_den_positive (chartPole J M S₀ U left true)) (raw_den_positive (chartPole J M S₀ U left false)))
  exact .andI (le_congr (.eqRefl _) (chart_refinement_eq_common J M S₀ U F left) hA)
    (le_trans hF (common_chart_input_later J M S₀ U F left))

private theorem right_degree_shape (p G V B N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let K := degreeCount p G V
    let d := pred (pred K+pred K)
    Γ ⊢[PRAAx] le one d ⋏ (length (numeratorBuffer (mesh p G V) K B N) ≐ succ (succ d)) := by
  let K := degreeCount p G V
  have hK : Γ ⊢[PRAAx] le two K := le_trans (Order.succ_le_succ hp) (le_add_right _ _)
  have k := Common.pos_of_two_le hK
  have hpK : Γ ⊢[PRAAx] le one (pred K) := Order.le_of_lt_succ (le_congr (.eqRefl two) k hK)
  have hd : Γ ⊢[PRAAx] le two (pred K+pred K) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hpK hpK)
  have e := Common.pos_of_two_le hd
  exact .andI (Order.le_of_lt_succ (le_congr (.eqRefl two) e hd))
    ((numerator_length (mesh p G V) K B N).eqTrans (congrSucc e))

/-- The left closure transfers to the common physical window at the marked rational height. -/
theorem left_numerator_window_against_cutoff_at_height (p B N h G V J M S₀ U H F t z T K P : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le one N) (hNB : Γ ⊢[PRAAx] le N B)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hLower : Γ ⊢[PRAAx] le (S₀*M) U) (hUpper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T true) F)
    (ht : Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t)
    (hP : Γ ⊢[PRAAx] le one P)
    (bot : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true false)
    (top : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true true)
    (far : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let E := (num 4*pw B (num 3))*(N+num 11)
    let D := T*unit p
    let W := num 11*unit p+(num 8*E)*T
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h)) (num 8*K*D+W*(M*P)) (h*((M*P)*D)) := by
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let A := commonClosureRefinement J M S₀ U F
  let f := commonChartInput J M S₀ U F true
  let E := (num 4*pw B (num 3))*(N+num 11)
  let D := T*unit p
  let W := num 11*unit p+(num 8*E)*T
  let Z := ap2 fullTurnName t z
  let a := qsub (naturalPoint B) (naturalPoint N)
  have hm := le_trans Common.one_le_two hM
  have hUp := le_trans (positive_product _ _ hS₀ hm) hLower
  have hD := positive_product _ _ hT (unit_positive p)
  have pay := common_payment C d J M S₀ U H T F true hF
  have left := left_numerator_closure_against_difference p B N G V J M S₀ U H f t z T hp
    (le_trans hN hNB) hN hBG hNG hV hM hS₀ hUp hU hT pay.andE₂ ht
  have e := chart_refinement_eq_common (Γ := Γ) J M S₀ U F true
  have wind := distance_congr (closure_refinement_congr C M S₀ U _ A true e)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) left
  have hMP := positive_product M P hm hP
  have sides := (distance_zero_iff _ (num 8*K) (M*P) hMP).iffMp
    (outer_sides_marked_height_bound C J M S₀ U A K P true hM hS₀ pay.andE₁ hP hLower hUpper bot top far)
  have window := right_window_from_left_closure C h J M S₀ H U A (qmul a Z) (num 8*K) (M*P) W D
    hM hS₀ pay.andE₁ hh hU hMP hD sides wind
  have read := (qmul_associative (reciprocal (naturalPoint h)) a Z).eqSymm.eqTrans
    ((qmul_congr (positive_part_scale B N h hNB hh) (.eqRefl Z)).eqTrans (qmul_commutative _ Z))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) window

/-- The common physical numerator window, closed to the left for N≤B,
gives the exact positive-part ramp target with an explicit finite error. -/
theorem left_numerator_window_against_cutoff_with_denominator (p B N h G V J M S₀ H F t z T K P : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le one N) (hNB : Γ ⊢[PRAAx] le N B)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T true) F)
    (ht : Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t)
    (hP : Γ ⊢[PRAAx] le one P)
    (bot : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true false)
    (top : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true true)
    (far : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P true) :
    let U := S₀*M
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let E := (num 4*pw B (num 3))*(N+num 11)
    let D := T*unit p
    let W := num 11*unit p+(num 8*E)*T
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h)) (num 8*K*D+W*(M*P)) (h*((M*P)*D)) :=
  left_numerator_window_against_cutoff_at_height p B N h G V J M S₀ (S₀*M) H F t z T K P
    hp hN hNB hBG hNG hV hM hS₀ hh (le_refl _) (mul_le_mul_left S₀ (le_succ_self M))
    (mul_le_mul_left S₀ hH) hT hF ht hP bot top far

/-- The closure error when the outer-side cap has unit denominator. -/
theorem left_numerator_window_against_cutoff (p B N h G V J M S₀ H F t z T K : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le one N) (hNB : Γ ⊢[PRAAx] le N B)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T true) F)
    (ht : Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t)
    (bot : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K true false)
    (top : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K true true)
    (far : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K true) :
    let U := S₀*M
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let E := (num 4*pw B (num 3))*(N+num 11)
    let D := T*unit p
    let W := num 11*unit p+(num 8*E)*T
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h)) (num 8*K*D+W*M) (h*(M*D)) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (left_numerator_window_against_cutoff_with_denominator p B N h G V J M S₀ H F t z T K one
      hp hN hNB hBG hNG hV hM hS₀ hh hH hT hF ht (le_refl one) bot top far)

/-- The right closure transfers to the same physical window at the marked rational height. -/
theorem right_numerator_window_against_zero_at_height (p B N h G V J M S₀ U H F T K P : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le two M)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hLower : Γ ⊢[PRAAx] le (S₀*M) U) (hUpper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T false) F)
    (hP : Γ ⊢[PRAAx] le one P)
    (bot : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false false)
    (top : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false true)
    (far : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U)) qzero
      (num 8*K*T+num 3*(M*P)) (h*((M*P)*T)) := by
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let A := commonClosureRefinement J M S₀ U F
  let f := commonChartInput J M S₀ U F false
  have hm := le_trans Common.one_le_two hM
  have hUp := le_trans (positive_product _ _ hS₀ hm) hLower
  have pay := common_payment C d J M S₀ U H T F false hF
  have shape := right_degree_shape p G V B N hp
  have right := right_closure_tolerance C d J M S₀ U H f T
    shape.andE₁ shape.andE₂ hM hS₀ hUp hU hT pay.andE₂
  have e := chart_refinement_eq_common (Γ := Γ) J M S₀ U F false
  have wind := distance_congr (closure_refinement_congr C M S₀ U _ A false e)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) right
  have hMP := positive_product M P hm hP
  have sides := (distance_zero_iff _ (num 8*K) (M*P) hMP).iffMp
    (outer_sides_marked_height_bound C J M S₀ U A K P false hM hS₀ pay.andE₁ hP hLower hUpper bot top far)
  exact right_window_from_right_closure C h J M S₀ H U A (num 8*K) (M*P) (num 3) T
    hM hS₀ pay.andE₁ hh hU hMP hT sides wind

/-- The original numerator window closed to the right, on exactly the
same physical refinement as the left theorem, is close to zero. -/
theorem right_numerator_window_against_zero_with_denominator (p B N h G V J M S₀ H F T K P : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le two M)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T false) F)
    (hP : Γ ⊢[PRAAx] le one P)
    (bot : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false false)
    (top : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false true)
    (far : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U (commonClosureRefinement J M S₀ U F) K P false) :
    let U := S₀*M
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U)) qzero
      (num 8*K*T+num 3*(M*P)) (h*((M*P)*T)) :=
  right_numerator_window_against_zero_at_height p B N h G V J M S₀ (S₀*M) H F T K P
    hp hM hS₀ hh (le_refl _) (mul_le_mul_left S₀ (le_succ_self M)) (mul_le_mul_left S₀ hH)
    hT hF hP bot top far

/-- The closure error when the outer-side cap has unit denominator. -/
theorem right_numerator_window_against_zero (p B N h G V J M S₀ H F T K : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le two M)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T false) F)
    (bot : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K false false)
    (top : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K false true)
    (far : let U := S₀*M
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ U (commonClosureRefinement J M S₀ U F) K false) :
    let U := S₀*M
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U)) qzero
      (num 8*K*T+num 3*M) (h*(M*T)) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (right_numerator_window_against_zero_with_denominator p B N h G V J M S₀ H F T K one
      hp hM hS₀ hh hH hT hF (le_refl one) bot top far)

/-- Left closure of the original numerator with all three outer-side
caps derived at the same precision as the numerator buffer. -/
theorem bounded_left_numerator_window_against_cutoff (p B N h G J M S₀ H F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le one N) (hNB : Γ ⊢[PRAAx] le N B)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hF : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T true) F)
    (ht : let V := outerSideRadius M H
      Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t) :
    let U := S₀*M
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let K := two*pw B (num 3)
    let E := (num 4*pw B (num 3))*(N+num 11)
    let D := T*unit p
    let W := num 11*unit p+(num 8*E)*T
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h)) (num 8*K*D+W*M) (h*(M*D)) := by
  let V := outerSideRadius M H
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let U := S₀*M
  let A := commonClosureRefinement J M S₀ U F
  have hA := (common_payment C d J M S₀ U H T F true hF).andE₁
  have hV : Γ ⊢[PRAAx] le (num 3) V :=
    le_congr (.eqRefl _) (by dsimp only [V,outerSideRadius]; ipra_ring)
      (le_add_right (num 3) (M+H+num 3))
  have caps := closure_numerator_caps p B N G J M H S₀ U A true (le_trans hN hNB) hN hBG hNG
    hM hS₀ hA (mul_le_mul_left S₀ hH) hNB pay
  exact left_numerator_window_against_cutoff p B N h G V J M S₀ H F t z T (two*pw B (num 3))
    hp hN hNB hBG hNG hV hM hS₀ hh hH hT hF ht caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂

/-- Right closure of the same original numerator with all three
outer-side caps derived at its common precision. -/
theorem bounded_right_numerator_window_against_zero (p B N h G J M S₀ H F T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hBN : Γ ⊢[PRAAx] le B N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hF : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T false) F) :
    let U := S₀*M
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let K := two*pw B (num 3)
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U)) qzero
      (num 8*K*T+num 3*M) (h*(M*T)) := by
  let V := outerSideRadius M H
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let U := S₀*M
  let A := commonClosureRefinement J M S₀ U F
  have hA := (common_payment C d J M S₀ U H T F false hF).andE₁
  have caps := closure_numerator_caps p B N G J M H S₀ U A false hB (le_trans hB hBN) hBG hNG
    hM hS₀ hA (mul_le_mul_left S₀ hH) hBN pay
  exact right_numerator_window_against_zero p B N h G V J M S₀ H F T (two*pw B (num 3))
    hp hM hS₀ hh hH hT hF caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂

private theorem split_smoothed_radius (x y K M N h E F W : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hm : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) (hE : Γ ⊢[PRAAx] le E W)
    (old : let P := pw N two
      Γ ⊢[PRAAx] distanceBounded x y (K*F+E*(M*P)) (h*((M*P)*F))) :
    let R := (h*M)*(N*N)
    Γ ⊢[PRAAx] distanceBounded x y (K*(h*F)+W*R) (R*(h*F)) := by
  let R := (h*M)*(N*N)
  have hMP := positive_product M (pw N two) hm (power_positive N two hN)
  have hR := positive_product (h*M) (N*N) (positive_product _ _ hh hm) (positive_product _ _ hN hN)
  have scaled := distance_radius_scale (positive_product _ _ hh (positive_product _ _ hMP hF)) hh old
  have P : Γ ⊢[PRAAx] M*pw N two ≐ M*(N*N) := congrMul (.eqRefl M) (Common.pw_two N)
  have nr := congrMul (congrAdd (.eqRefl (K*F)) (congrMul (.eqRefl E) P)) (.eqRefl h)
  have dr := congrMul (congrMul (.eqRefl h) (congrMul P (.eqRefl F))) (.eqRefl h)
  have read : Γ ⊢[PRAAx] distanceBounded x y (K*(h*F)+E*R) (R*(h*F)) :=
    distance_congr (.eqRefl _) (.eqRefl _) (nr.eqTrans (by dsimp only [R]; ipra_ring))
      (dr.eqTrans (by dsimp only [R]; ipra_ring)) scaled
  exact distance_radius_mono_same (positive_product _ _ hR (positive_product _ _ hh hF))
    (add_le_add_left (K*(h*F)) (mul_le_mul_right R hE)) read

/-- Both branches share the marked physical window and retain inverse-square side decay. -/
theorem numerator_window_against_ramp_at_height (p B N X h G J M S₀ U H F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le N X) (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hLower : Γ ⊢[PRAAx] le (S₀*M) U) (hUpper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hFl : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T true) F)
    (hFr : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T false) F)
    (ht : let V := outerSideRadius M H
      Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t) :
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let K := two*pw B (num 3)
    let L := h*(T*unit p)
    let E := num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T
    let R := (h*M)*(N*N)
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h))
      (num 8*K*L+E*R) (R*L) := by
  let V := outerSideRadius M H
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let A := commonClosureRefinement J M S₀ U F
  let K := two*pw B (num 3)
  let P := pw N two
  let D := T*unit p
  let E := num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T
  let W := num 11*unit p+(num 8*((num 4*pw B (num 3))*(N+num 11)))*T
  let Z := ap2 fullTurnName t z
  let x := rightNumeratorWindow C h (A*S₀) H (A*U)
  let y := qmul Z (radiusPoint (monus B N) h)
  have hm := le_trans Common.one_le_two hM
  have hV : Γ ⊢[PRAAx] le (num 3) V :=
    le_congr (.eqRefl _) (by dsimp only [V,outerSideRadius]; ipra_ring)
      (le_add_right (num 3) (M+H+num 3))
  have hA := (common_payment C d J M S₀ U H T F true hFl).andE₁
  have hP := power_positive N two hN
  have hD := positive_product _ _ hT (unit_positive p)
  have hW : Γ ⊢[PRAAx] le W E :=
    add_le_add_left (num 11*unit p)
      (mul_le_mul_right T (mul_le_mul_left (num 8)
        (mul_le_mul_left (num 4*pw B (num 3)) (add_le_add_right (num 11) hX))))
  refine .orE (le_total N B) ?_ ?_
  · have caps := closure_numerator_caps_with_denominator p B N G J M H S₀ U A true
      hB.wk hN.wk hBG.wk hNG.wk hM.wk hS₀.wk hA.wk hU.wk Prf.hyp0 pay.wk
    have left := left_numerator_window_against_cutoff_at_height p B N h G V J M S₀ U H F t z T K P
      hp.wk hN.wk Prf.hyp0 hBG.wk hNG.wk hV.wk hM.wk hS₀.wk hh.wk hLower.wk hUpper.wk hU.wk
      hT.wk hFl.wk ht.wk hP.wk
      caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂
    exact split_smoothed_radius x y (num 8*K) M N h W D E hh.wk hm.wk hN.wk hD.wk hW.wk left
  · have caps := closure_numerator_caps_with_denominator p B N G J M H S₀ U A false
      hB.wk hN.wk hBG.wk hNG.wk hM.wk hS₀.wk hA.wk hU.wk Prf.hyp0 pay.wk
    have right := right_numerator_window_against_zero_at_height p B N h G V J M S₀ U H F T K P
      hp.wk hM.wk hS₀.wk hh.wk hLower.wk hUpper.wk hU.wk hT.wk hFr.wk hP.wk
      caps.andE₁ caps.andE₂.andE₁ caps.andE₂.andE₂
    have hMP := positive_product M P hm hP
    have grown := distance_radius_scale (positive_product _ _ hh (positive_product _ _ hMP hT)).wk
      (unit_positive p) right
    have read : (_ :: Γ) ⊢[PRAAx] distanceBounded x y
        (num 8*K*D+(num 3*unit p)*(M*P)) (h*((M*P)*D)) :=
      distance_congr (.eqRefl _) (cutoff_target_zero B N h Z Prf.hyp0 hh.wk).eqSymm
        (by dsimp only [D]; ipra_ring) (by dsimp only [D]; ipra_ring) grown
    have h3 : Γ ⊢[PRAAx] le (num 3*unit p) E :=
      le_trans (mul_le_mul_right (unit p)
        (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 3) (num 8))))
        (le_add_right (num 11*unit p) _)
    exact split_smoothed_radius x y (num 8*K) M N h (num 3*unit p) D E hh.wk hm.wk hN.wk hD.wk h3.wk read

/-- Scalar closure on the same physical refinement in both branches of
the cutoff. The common winding error is uniform up to index X, while
the outer-side error retains the inverse square at the actual index. -/
theorem numerator_window_against_ramp_with_inverse_square (p B N X h G J M S₀ H F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le N X) (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hFl : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T true) F)
    (hFr : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T false) F)
    (ht : let V := outerSideRadius M H
      Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t) :
    let U := S₀*M
    let V := outerSideRadius M H
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := commonClosureRefinement J M S₀ U F
    let K := two*pw B (num 3)
    let L := h*(T*unit p)
    let E := num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T
    let R := (h*M)*(N*N)
    Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h (A*S₀) H (A*U))
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h))
      (num 8*K*L+E*R) (R*L) :=
  numerator_window_against_ramp_at_height p B N X h G J M S₀ (S₀*M) H F t z T
    hp hB hN hX hBG hNG hM hS₀ hh (le_refl _) (mul_le_mul_left S₀ (le_succ_self M))
    (mul_le_mul_left S₀ hH) hT pay hFl hFr ht

/-- The original cutoff at the marked height, with a separate cap for the rounded phase error. -/
theorem cutoff_window_against_positive_part_at_height (s p kB kN B N X h G J M S₀ U H Mh F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le N X) (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hLower : Γ ⊢[PRAAx] le (S₀*M) U) (hUpper : Γ ⊢[PRAAx] le U (S₀*succ M))
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hPhase : Γ ⊢[PRAAx] le U (S₀*Mh))
    (hT : Γ ⊢[PRAAx] le one T)
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN) (htN : Γ ⊢[PRAAx] le (clock s) kN)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hFl : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T true) F)
    (hFr : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T false) F)
    (ht : let V := outerSideRadius M H
      Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t) :
    let A := commonClosureRefinement J M S₀ U F
    let K := num 8*(two*pw B (num 3))
    let W := h*(T*unit p)
    let E := num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T
    let R := (h*M)*(N*N)
    let L := phaseErrorDenominator s p h
    let Q := phaseErrorNumerator s p B Mh
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h (A*S₀) H (A*U) N)
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h))
      (K*(W*L)+(E*L+Q*W)*R) (R*(W*L)) := by
  let V := outerSideRadius M H
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
  let A := commonClosureRefinement J M S₀ U F
  let S := A*S₀
  have hA := (common_payment C d J M S₀ U H T F true hFl).andE₁
  have hS := positive_product _ _ hA hS₀
  have hV : Γ ⊢[PRAAx] le (H+two) V :=
    le_congr (.eqRefl _) (by dsimp only [V,outerSideRadius]; ipra_ring)
      (le_add_right (H+two) (M+num 4))
  have wind := numerator_window_against_ramp_at_height p B N X h G J M S₀ U H F t z T
    hp hB hN hX hBG hNG hM hS₀ hh hLower hUpper hU hT pay hFl hFr ht
  exact cutoff_window_from_split_numerator s p kB kN B N h S H (A*U) G V Mh _ _
    (h*M) _ (h*(T*unit p)) hB hN hh hS
    (le_congr (.eqRefl _) (mul_assoc A S₀ H).eqSymm (mul_le_mul_left A hU))
    (le_congr (.eqRefl _) (mul_assoc A S₀ Mh).eqSymm (mul_le_mul_left A hPhase))
    hBG hNG hpB hpN htN hV
    (positive_product _ _ hh (le_trans Common.one_le_two hM))
    (positive_product _ _ hh (positive_product _ _ hT (unit_positive p))) wind

/-- The literal sampled cutoff is close to its positive-part value on
the shared physical right edge, with separate contour and uniform errors. -/
theorem cutoff_window_against_positive_part (s p kB kN B N X h G J M S₀ H F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le N X) (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN) (htN : Γ ⊢[PRAAx] le (clock s) kN)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p))
    (hFl : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T true) F)
    (hFr : let V := outerSideRadius M H
      let d := pred (pred (degreeCount p G V)+pred (degreeCount p G V))
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ (S₀*M) H T false) F)
    (ht : let V := outerSideRadius M H
      Γ ⊢[PRAAx] le (turnClock (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) T) t) :
    let U := S₀*M
    let A := commonClosureRefinement J M S₀ U F
    let K := num 8*(two*pw B (num 3))
    let W := h*(T*unit p)
    let E := num 11*unit p+(num 8*((num 4*pw B (num 3))*(X+num 11)))*T
    let R := (h*M)*(N*N)
    let L := phaseErrorDenominator s p h
    let Q := phaseErrorNumerator s p B M
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h (A*S₀) H (A*U) N)
      (qmul (ap2 fullTurnName t z) (radiusPoint (monus B N) h))
      (K*(W*L)+(E*L+Q*W)*R) (R*(W*L)) :=
  cutoff_window_against_positive_part_at_height s p kB kN B N X h G J M S₀ (S₀*M) H M F t z T
    hp hB hN hX hBG hNG hM hS₀ hh (le_refl _) (mul_le_mul_left S₀ (le_succ_self M))
    (mul_le_mul_left S₀ hH) (le_refl _) hT hpB hpN htN pay hFl hFr ht

/-- The original rounded cutoff can receive either closure estimate at
the identical physical window, keeping both original phase clocks. -/
theorem cutoff_window_from_numerator (s p kB kN B N h S H U G V Y R E : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (ht : Γ ⊢[PRAAx] le (clock s) kN) (hV : Γ ⊢[PRAAx] le (H+two) V)
    (hR : Γ ⊢[PRAAx] le one R)
    (wind : Γ ⊢[PRAAx] distanceBounded
      (rightNumeratorWindow (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) h S H U) Y E R) :
    let P := pw N two
    let D := unit (clock s)*unit p*(weightDenominator h S*P)
    let A := (two*U)*pw B (num 3)*((num 9*P+num 3)*unit p+num 352*unit (clock s))
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h S H U N) Y (A*R+E*D) (D*R) := by
  have hd := positive_product _ _ (positive_product _ _ (unit_positive (clock s)) (unit_positive p))
    (positive_product _ _ (weight_denominator_positive h S hh hS) (power_positive N two hN))
  exact distance_triangle _ _ _ _ _ _ _ hd hR
    (cutoff_window_against_numerator s p kB kN B N h S H U G V hB hN hh hS hU hBG hNG hpB hpN ht hV) wind

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScalarClosureTransfer
