import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFoldPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedRectangleVerifier

/-! # Object precision transfer on the fixed selected left window -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedRightContourRootSum (contourStep)
open RetainedLeftContourFold (queryRows weightRows quotientSample weight_lookup subst_weightRows)
open RetainedLeftContourKernel (rowWeight)
open RetainedHorizontalContourFold (denominatorGuard retained_fold_eq_of_guard)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedContourFoldPrecision (weightDistances factorBounds per_root_precision)
open RetainedSelectedRectangleVerifier (samplingPrecision sampling_precision_power)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left)
open ComplexLogarithmRemainder (normSq normSq_eval eval_re_code eval_im_code)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (contourStep S) one S := by
  let I := ComplexPhase.numerator (one : PTm n) zero
  have e : Γ ⊢[PRAAx] normSq I ≐ one := by
    apply deriveNat
    simp only [I,ComplexPhase.numerator,normSq_eval,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact bounded_of_same_denominator hS (ofGaussian_represents I S hS)
    (le_congr e.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem weight_later (p t y h S L U j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (rowWeight t y h S L U j) (rowWeight p y h S L U j)
      (RetainedRealKernelPrecision.precisionNumerator y h) (S*unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hS (unit_positive p) (step_bound S hS)
      (RetainedRealKernelPrecision.kernel_later p t y h L S j U hy hh hS hL hpt))

theorem weight_rows_later (p t y h S L U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] weightDistances (weightRows t y h S L U) (weightRows p y h S L U)
      (two*U) (RetainedRealKernelPrecision.precisionNumerator y h) (S*unit p) := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  have hL' : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hL.shift.wk
  have d := weight_later (Γ := Δ) (s p) (s t) (s y) (s h) (s S) (s L) (s U) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk hL' (Order.shift_le hpt).wk
  have e (v : PTm n) := weight_lookup (Γ := Δ) (s v) (s y) (s h) (s S) (s L) (s U) j Prf.hyp0
  simpa only [s,j,Δ,Syn.shift,PTm.subst_mul,subst_weightRows,subst_unit,
    RetainedRealKernelPrecision.subst_precisionNumerator,two,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ] using
    distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) d

def precisionNumerator (y h q ordinal J k U B : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  length (roots (sndT T) q (fstT T) J k)*(two*U*(B*RetainedRealKernelPrecision.precisionNumerator y h))

/-- At the chosen abscissa the phase error of the literal quotient is
bounded by the actual two-index count times the per-cell precision. -/
theorem left_later (p t y h q ordinal J k S L U B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hA : Γ ⊢[PRAAx] le one A) (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hguard : Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k) (queryRows J S L U) (two*U))
    (clearance : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k) (queryRows J S L U) (two*U) B A) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample t y h q ordinal J k S L U)
      (quotientSample p y h q ordinal J k S L U) (precisionNumerator y h q ordinal J k U B)
      (A*(S*unit p)) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let V := queryRows J S L U
  let M := two*U
  let W := fun r => weightRows r y h S L U
  have fold := per_root_precision R V (W t) (W p) M B A (RetainedRealKernelPrecision.precisionNumerator y h) (S*unit p)
    hA (positive_product _ _ hS (unit_positive p)) (weight_rows_later p t y h S L U hy hh hS hL hpt)
    clearance
  have e (r : PTm n) := retained_fold_eq_of_guard q ordinal J k V (W r) M hs hguard
  exact distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) fold

theorem left_later_paid_of_le (v p t y h q ordinal J k S L U B A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hA : Γ ⊢[PRAAx] le one A) (hpt : Γ ⊢[PRAAx] le p t)
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (precisionNumerator y h q ordinal J k U B)) p)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hguard : Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k) (queryRows J S L U) (two*U))
    (clearance : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k) (queryRows J S L U) (two*U) B A) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample t y h q ordinal J k S L U)
      (quotientSample p y h q ordinal J k S L U) one (unit v) := by
  let C := precisionNumerator y h q ordinal J k U B
  have pad {x y : PTm n} (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] le y (x*y) :=
    le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right y hx)
  have large : Γ ⊢[PRAAx] le (unit p) (A*(S*unit p)) := le_trans (pad hS) (pad hA)
  have clock : Γ ⊢[PRAAx] le (unit (samplingPrecision v C)) (unit p) :=
    pw_le_pw_exp Common.one_le_two hclock
  have pay : Γ ⊢[PRAAx] le (C*unit v) (one*(A*(S*unit p))) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (sampling_precision_power v C) (le_trans clock large))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hA (positive_product _ _ hS (unit_positive p)))
    (unit_positive v) pay (left_later p t y h q ordinal J k S L U B A hy hh hS hL hA hpt hs hguard clearance)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourPrecision
