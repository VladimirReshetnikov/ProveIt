import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourIntegration
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitQuotientError
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude

/-! Pointwise value replacement in the original selected right-contour fold. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourValueTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product bounded_product_one
  bounded_product_one_left bounded_difference_one)
open GaussianRationalFiniteSum (sum)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open QuarticTaylorBudgets (strictBinaryLength)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open RetainedRightContourRootSum (rowCount subst_rowCount rowWeight weightRows subst_weightRows
  queryRows subst_queryRows query_lookup weight_lookup kernel contourStep kernelDenominator
  kernel_denominator_lower quotientBody quotient_at foldData subst_foldData right_height_window_fits)
open RetainedRightContourKernelError (phaseBudget contour_step_bound)
open RetainedRightContourIntegration (quotientSample)
open RetainedTaylorSplitQuotientError (logarithmicDerivative returnedBuffer subst_logarithmicDerivative
  subst_returnedBuffer)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open QuadraticRightBoxGrid (centeredVertex)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator and denominator of a uniform bound on the literal oriented row weight. -/
def weightNumerator (y h : PTm n) : PTm n := num 3*phaseBudget y h

def weightDenominator (h S : PTm n) : PTm n := S*(num 6*h)

ipra_subst weightNumerator
ipra_subst weightDenominator

private theorem six_height_positive (h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (num 6*h) :=
  positive_product _ _ (Common.one_le_succ (num 5)) hh

theorem weight_denominator_positive (h S : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (weightDenominator h S) :=
  positive_product _ _ hS (six_height_positive h hh)

private theorem cubic_power_bound (p N S H j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (natScale (pw N (num 3)) (ComplexPhase.sample p N (S*H) j S))
      (num 3*pw N (num 3)) one :=
  bound_congr (natScale_as_product _ _).eqSymm (mul_comm _ _) (.eqRefl _)
    (bounded_product_one (natural_point_bound _)
      (ComplexPhaseMagnitude.sample_bound_three p N (S*H) j S (.andI hN hS)))

/-- The original row weight includes its contour step and exact kernel denominator. -/
theorem weight_bound (p y h S H j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (rowWeight p y h S H j) (weightNumerator y h) (weightDenominator h S) := by
  let D := kernelDenominator h S H j
  let N := weightNumerator y h
  have h6h := six_height_positive h hh
  have hn := bounded_difference_one
    (cubic_power_bound p (y+h) S H j (le_trans hy (le_add_right y h)) hS)
    (cubic_power_bound p y S H j hy hS)
  have eN : Γ ⊢[PRAAx] (num 3*pw (y+h) (num 3)+num 3*pw y (num 3)) ≐ N := by
    dsimp only [N,weightNumerator,phaseBudget]
    ipra_ring
  have nr := bound_congr (.eqRefl _) eN (.eqRefl _) hn
  have recip : Γ ⊢[PRAAx] bounded (reciprocal D) one (num 6*h) :=
    GaussianRationalLowerBounds.inverse_bound _ _ _ h6h (le_refl one) (kernel_denominator_lower h S H j hS)
  have k : Γ ⊢[PRAAx] bounded (kernel p y h S H j) N (num 6*h) :=
    bound_congr (.eqRefl _) (Common.mul_one_right N) (.eqRefl _)
      (bounded_product_one_left h6h nr recip)
  exact bound_congr (.eqRefl _) (one_mul N) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hS h6h (contour_step_bound S hS) k)

def productBody : PTm 2 :=
  qmul (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

theorem product_at (W A i : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody i (pairT W A) ≐ qmul (entry W i) (entry A i) := by
  simp only [inst2,productBody,GaussianRationalHorner.subst_qmul,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl i))
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (snd_pair _ _) (.eqRefl i))

/-- Replace the quotient by the full-mesh table A, preserving exactly the
selected subwindow and original oriented weights. -/
def weightedWindow (p y h S H U A : PTm n) : PTm n :=
  let a := monus (S*H) U
  let M := two*U
  sum productBody M (pairT (segment (weightRows p y h S H) a M) (segment A a M))

/-- The window uses the full-mesh indices a+i and the exact centered
right-edge vertices used by the returned-buffer derivative. -/
def windowValuesDistance (q ordinal J k S H U A C D : PTm n) : Fm PTm n :=
  let s (x : PTm n) := Syn.shift x
  let j := monus (s S*s H) (s U)+var 0
  .all (lt (var 0) (two*s U) ⟶ distanceBounded
    (logarithmicDerivative (returnedBuffer (s q) (s ordinal) (s J) (s k))
      (centeredVertex (s J) (s S) (s H) (two*s S) j))
    (entry (s A) j) (s C) (s D))

theorem window_index (S H U i : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hi : Γ ⊢[PRAAx] lt i (two*U)) :
    Γ ⊢[PRAAx] lt (monus (S*H) U+i) (rowCount S H) := by
  let a := monus (S*H) U
  exact le_trans (le_congr (add_succ a i) (.eqRefl _) (add_le_add_left a hi))
    (right_height_window_fits S H U hU)

/-- Exact object-theoretic readback of a row of the existing quotient
fold at its original full-mesh index. -/
theorem quotient_window_row (p y h q ordinal J k S H U i : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hi : Γ ⊢[PRAAx] lt i (two*U)) :
    let a := monus (S*H) U
    let M := two*U
    let j := a+i
    Γ ⊢[PRAAx] inst2 quotientBody i (foldData (buffer q ordinal J k)
      (segment (queryRows J S H) a M) (segment (weightRows p y h S H) a M)) ≐
      qmul (rowWeight p y h S H j)
        (logarithmicDerivative (returnedBuffer q ordinal J k) (centeredVertex J S H (two*S) j)) := by
  let a := monus (S*H) U
  let M := two*U
  let j := a+i
  let V := segment (queryRows J S H) a M
  let W := segment (weightRows p y h S H) a M
  have hj := window_index S H U i hU hi
  have ev := (segment_lookup _ _ _ _ hi).eqTrans (query_lookup J S H j hj)
  have ew := (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup p y h S H j hj)
  have e : Γ ⊢[PRAAx] logarithmicDerivative (returnedBuffer q ordinal J k) (entry V i) ≐
      logarithmicDerivative (returnedBuffer q ordinal J k) (centeredVertex J S H (two*S) j) := by
    ipra_congr (logarithmicDerivative (var 0) (var 1) : PTm 2) with [.eqRefl _,ev]
  exact (quotient_at (buffer q ordinal J k) V W i).eqTrans (qmul_congr ew e)

/-- Sum the weighted pointwise errors at the exact original right-contour rows. -/
theorem window_value_error (p y h q ordinal J k S H U A C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] windowValuesDistance q ordinal J k S H U A C D) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample p y h q ordinal J k S H U)
      (weightedWindow p y h S H U A) ((two*U)*(weightNumerator y h*C)) (weightDenominator h S*D) := by
  let a := monus (S*H) U
  let M := two*U
  let V := segment (queryRows J S H) a M
  let W := segment (weightRows p y h S H) a M
  let A₀ := segment A a M
  refine sum_distance quotientBody productBody M (foldData (buffer q ordinal J k) V W) (pairT W A₀)
    (weightNumerator y h*C) (weightDenominator h S*D)
    (positive_product _ _ (weight_denominator_positive h S hh hS) hD) (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let j := monus (s S*s H) (s U)+i
  let W' := segment (weightRows (s p) (s y) (s h) (s S) (s H)) (monus (s S*s H) (s U)) (two*s U)
  let A' := segment (s A) (monus (s S*s H) (s U)) (two*s U)
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  have hit := window_index (s S) (s H) (s U) i hUs hi
  have e := quotient_window_row (s p) (s y) (s h) (s q) (s ordinal) (s J) (s k) (s S) (s H) (s U) i hUs hi
  have ew : Δ ⊢[PRAAx] entry W' i ≐ rowWeight (s p) (s y) (s h) (s S) (s H) j :=
    (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup _ _ _ _ _ _ hit)
  have eA : Δ ⊢[PRAAx] entry A' i ≐ entry (s A) j := segment_lookup _ _ _ _ hi
  have ea := (product_at W' A' i).eqTrans (qmul_congr ew eA)
  have hw := weight_bound (Γ := Δ) (s p) (s y) (s h) (s S) (s H) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk
  have dw := weight_denominator_positive (Γ := Δ) (s h) (s S) (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk
  have d : Δ ⊢[PRAAx] distanceBounded
      (logarithmicDerivative (returnedBuffer (s q) (s ordinal) (s J) (s k))
        (centeredVertex (s J) (s S) (s H) (two*s S) j)) (entry (s A) j) (s C) (s D) :=
    .impE hd.allOpen.wk hi
  have r := distance_mul_left dw (Order.shift_one_le hD).wk hw d
  simp only [V,W,A₀,a,M,Syn.shift,PTm.subst_monus,PTm.subst_mul,subst_foldData,subst_segment,
    subst_weightRows,subst_queryRows,subst_pairT,subst_weightNumerator,subst_weightDenominator,
    buffer,GaussianTaylorSplitCore.subst_returnedPolynomial,NonprincipalExponentTaylorSplit.subst_source,
    GeneratedExponentTables.subst_block,subst_entry,subst_fstT,subst_sndT,QuadraticTaylorSplit.subst_horizon,
    QuadraticTaylorSplit.subst_splitStage,two,one,PTm.subst_succ,PTm.subst_zero]
  exact distance_congr e.eqSymm ea.eqSymm (.eqRefl _) (.eqRefl _) r

/-- Precision reserve for a unit dyadic fold error, independent of the mesh size. -/
def valueClock (v y h H : PTm n) : PTm n :=
  v+strictBinaryLength (two*H*weightNumerator y h)

/-- A uniform pointwise dyadic error pays a uniform fold error at the
computed reserve, using the original contour step to cancel the mesh size. -/
theorem window_value_error_dyadic (v r p y h q ordinal J k S H U A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hr : Γ ⊢[PRAAx] le (valueClock v y h H) r)
    (hd : Γ ⊢[PRAAx] windowValuesDistance q ordinal J k S H U A one (unit r)) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample p y h q ordinal J k S H U)
      (weightedWindow p y h S H U A) one (unit v) := by
  let B := weightNumerator y h
  let C := two*H*B
  let l := strictBinaryLength C
  have bin : Γ ⊢[PRAAx] le C (unit l) :=
    le_trans (le_trans (Common.le_add_monus C one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have clock : Γ ⊢[PRAAx] le (C*unit v) (unit (valueClock v y h H)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two v l).eqSymm)
      (mul_le_mul_right (unit v) bin)
  have paid : Γ ⊢[PRAAx] le (C*unit v) (unit r) := le_trans clock (pw_le_pw_exp Common.one_le_two hr)
  have count : Γ ⊢[PRAAx] le ((two*U)*(B*one)) (S*C) :=
    le_congr (by ipra_ring) (by dsimp only [C]; ipra_ring) (mul_le_mul_left (two*B) hU)
  have total : Γ ⊢[PRAAx] le (((two*U)*(B*one))*unit v) (weightDenominator h S*unit r) :=
    le_trans (mul_le_mul_right (unit v) count)
      (le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left S paid))
        (le_congr (by ipra_ring) (by dsimp only [weightDenominator]; ipra_ring)
          (mul_le_mul_left S (mul_le_mul_right (unit r) (six_height_positive h hh)))))
  exact distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (weight_denominator_positive h S hh hS) (unit_positive r)) (unit_positive v)
    (le_congr (.eqRefl _) (one_mul _).eqSymm total)
    (window_value_error p y h q ordinal J k S H U A one (unit r) hy hh hS hU (unit_positive r) hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourValueTransfer
