import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFoldPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedRectangleVerifier

/-! # Object precision bounds at the original horizontal quotient folds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourGeometry (centered rowCount subst_rowCount top_span bottom_span)
open RetainedHorizontalContourFold (queryRows weightRows query_lookup weight_lookup subst_queryRows subst_weightRows)
open RetainedHorizontalContourClearance (heightGuard height_guard_at factor_lower horizontal_fold_of_clearance
  rootGapDenominator rootGapNumerator subst_rootGapDenominator subst_rootGapNumerator)
open RetainedHorizontalContourKernel (row_weight_later)
open RetainedRightContourKernelError (phaseBudget subst_phaseBudget)
open RetainedContourFoldPrecision (weightDistances columnBounds factorBounds per_root_precision)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSelectedRectangleVerifier (samplingPrecision sampling_precision_power)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qsub distanceBounded subst_qsub)
open GaussianRationalReciprocal (reciprocal bound_congr subst_reciprocal)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalLowerBounds (inverse_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightNumerator (y h S : PTm n) : PTm n := (S*S)*(num 4*phaseBudget y h)

def weightDenominator (p h S a b : PTm n) : PTm n := S*((h*(ad a b*ad a b))*unit p)

ipra_subst weightNumerator
ipra_subst weightDenominator [ad]

/-- Every literal weight row admits the original dyadic precision
estimate at the same abscissa and signed height. -/
theorem weight_rows_later (p t y h S L a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one (ad a b))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] weightDistances (weightRows t y h S L a b) (weightRows p y h S L a b)
      (rowCount S L) (weightNumerator y h S) (weightDenominator p h S a b) := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  have ht' : Δ ⊢[PRAAx] le one (ad (s a) (s b)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,ad,PTm.subst_add,PTm.subst_monus,one,
      ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using ht.shift.wk
  have hp' : Δ ⊢[PRAAx] le (s p) (s t) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le] using hpt.shift.wk
  have e := row_weight_later (s p) (s t) (s y) (s h) (s L+j) (s S) (s a) (s b)
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk ht' hp'
  have eq (u : PTm n) := weight_lookup (s u) (s y) (s h) (s S) (s L) (s a) (s b) j
    (Prf.hyp0 : Δ ⊢[PRAAx] lt j (rowCount (s S) (s L)))
  have rows := distance_congr (eq t).eqSymm (eq p).eqSymm (.eqRefl _) (.eqRefl _) e
  simpa only [s,j,Δ,Syn.shift,subst_rowCount,subst_weightRows,weightNumerator,weightDenominator,
    PTm.subst_mul,PTm.subst_num,subst_phaseBudget,subst_unit,ad,PTm.subst_add,PTm.subst_monus] using rows

private theorem horizontal_column_bounds (R J S L a b i B A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator S (entry R i)) (B*rootGapNumerator S a b (entry R i))) :
    Γ ⊢[PRAAx] columnBounds R (queryRows J S L a b) (rowCount S L) i B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let z := centered (s J) (s L+j) (s S) (s a) (s b)
  have gap' : Δ ⊢[PRAAx] le (s A*rootGapDenominator (s S) r) (s B*rootGapNumerator (s S) (s a) (s b) r) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_rootGapDenominator,subst_rootGapNumerator,
      subst_entry,r] using gap.shift.wk
  have qeq := query_lookup (s J) (s S) (s L) (s a) (s b) j
    (Prf.hyp0 : Δ ⊢[PRAAx] lt j (rowCount (s S) (s L)))
  have inv := inverse_bound (qsub z r) (s A) (s B) (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk
    (factor_lower (s J) (s L+j) (s S) (s a) (s b) r (s A) (s B)
      (Order.shift_one_le hS).wk (Order.shift_one_le hB).wk gap')
  have exact_eq : Δ ⊢[PRAAx] reciprocal (qsub (entry (queryRows (s J) (s S) (s L) (s a) (s b)) j) r) ≐
      reciprocal (qsub z r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [qeq,.eqRefl r] using [z]
  simpa only [s,j,Δ,Syn.shift,subst_rowCount,subst_queryRows,r] using
    bound_congr exact_eq.eqSymm (.eqRefl _) (.eqRefl _) inv

/-- The same certified height gap pays every reciprocal factor of
every emitted query, preserving the root occurrence indices. -/
theorem horizontal_factor_bounds (R J S L a b B A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] heightGuard R S a b A B) :
    Γ ⊢[PRAAx] factorBounds R (queryRows J S L a b) (rowCount S L) B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hg' : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s a) (s b) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,RetainedHorizontalContourClearance.subst_heightGuard] using hg.shift.wk
  have out := horizontal_column_bounds (s R) (s J) (s S) (s L) (s a) (s b) i (s B) (s A)
    (Order.shift_one_le hS).wk (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk
    (height_guard_at (s R) (s S) (s a) (s b) (s A) (s B) i hg' Prf.hyp0)
  simpa only [s,i,Δ,Syn.shift,subst_length,subst_rowCount,subst_queryRows] using out

/-- The full integer numerator of the precision error, accounting for
all emitted horizontal cells and all actual root occurrences. -/
def precisionNumerator (y h q ordinal J k S L B : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  length R*(rowCount S L*(B*weightNumerator y h S))

private theorem weight_denominator_positive (p h S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one (ad a b)) :
    Γ ⊢[PRAAx] le one (weightDenominator p h S a b) :=
  positive_product _ _ hS (positive_product _ _ (positive_product _ _ hh (positive_product _ _ ht ht)) (unit_positive p))

/-- At fixed rational geometry and fixed returned split, the actual
horizontal Horner quotient admits the summed object dyadic error. -/
theorem horizontal_later (p t y h q ordinal J k S L a b B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le one (ad a b)) (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S a b A B) :
    Γ ⊢[PRAAx] distanceBounded (horizontalSample t y h q ordinal J k S L a b)
      (horizontalSample p y h q ordinal J k S L a b) (precisionNumerator y h q ordinal J k S L B)
      (A*weightDenominator p h S a b) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let V := queryRows J S L a b
  let M := rowCount S L
  let W := fun r => weightRows r y h S L a b
  have e (r : PTm n) := horizontal_fold_of_clearance r y h q ordinal J k S L a b A B hS hA hB hs hg
  have fold := per_root_precision R V (W t) (W p) M B A (weightNumerator y h S) (weightDenominator p h S a b)
    hA (weight_denominator_positive p h S a b hh hS ht)
    (weight_rows_later p t y h S L a b hy hh hS ht hpt) (horizontal_factor_bounds R J S L a b B A hS hA hB hg)
  exact distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) fold

/-- The same-mesh quotient error is at most `2^(-v)` once the original
precision pays its exact integer cell budget. -/
theorem horizontal_later_paid_of_le (v p t y h q ordinal J k S L a b B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le one (ad a b))
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (precisionNumerator y h q ordinal J k S L B)) p)
    (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S a b A B) :
    Γ ⊢[PRAAx] distanceBounded (horizontalSample t y h q ordinal J k S L a b)
      (horizontalSample p y h q ordinal J k S L a b) one (unit v) := by
  let C := precisionNumerator y h q ordinal J k S L B
  let D := weightDenominator p h S a b
  have hb := weight_denominator_positive p h S a b hh hS ht
  have pad {x y : PTm n} (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] le y (x*y) :=
    le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right y hx)
  have large : Γ ⊢[PRAAx] le (unit p) (A*D) :=
    le_trans (pad (positive_product _ _ hh (positive_product _ _ ht ht))) (le_trans (pad hS) (pad hA))
  have clock : Γ ⊢[PRAAx] le (unit (samplingPrecision v C)) (unit p) := pw_le_pw_exp Common.one_le_two hclock
  have pay : Γ ⊢[PRAAx] le (C*unit v) (one*(A*D)) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (sampling_precision_power v C) (le_trans clock large))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hA hb) (unit_positive v) pay
    (horizontal_later p t y h q ordinal J k S L a b B A hy hh hS hA hB ht hpt hs hg)

/-- Use the exact precision selected by the payment clock. -/
theorem horizontal_later_paid (v t y h q ordinal J k S L a b B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le one (ad a b))
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (precisionNumerator y h q ordinal J k S L B)) t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S a b A B) :
    let p := samplingPrecision v (precisionNumerator y h q ordinal J k S L B)
    Γ ⊢[PRAAx] distanceBounded (horizontalSample t y h q ordinal J k S L a b)
      (horizontalSample p y h q ordinal J k S L a b) one (unit v) :=
  horizontal_later_paid_of_le v _ t y h q ordinal J k S L a b B A hy hh hS hA hB ht (le_refl _) hclock hs hg

/-- A common sufficient original precision pays both actual horizontal
quotients of the rectangle, with their own signed height guards. -/
theorem horizontal_pair_later_paid (v p t y h q ordinal J k S L U B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hU : Γ ⊢[PRAAx] le one U)
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (precisionNumerator y h q ordinal J k S L B)) p)
    (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hLower : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S zero U A B)
    (hUpper : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S U zero A B) :
    Γ ⊢[PRAAx] distanceBounded (horizontalSample t y h q ordinal J k S L zero U)
      (horizontalSample p y h q ordinal J k S L zero U) one (unit v) ⋏
      distanceBounded (horizontalSample t y h q ordinal J k S L U zero)
        (horizontalSample p y h q ordinal J k S L U zero) one (unit v) := by
  have hbot : Γ ⊢[PRAAx] le one (ad zero U) := le_congr (.eqRefl _) (bottom_span U).eqSymm hU
  have htop : Γ ⊢[PRAAx] le one (ad U zero) := le_congr (.eqRefl _) (top_span U).eqSymm hU
  exact .andI (horizontal_later_paid_of_le v p t y h q ordinal J k S L zero U B A hy hh hS hA hB
    hbot hclock hpt hs hLower) (horizontal_later_paid_of_le v p t y h q ordinal J k S L U zero B A
    hy hh hS hA hB htop hclock hpt hs hUpper)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPrecision
