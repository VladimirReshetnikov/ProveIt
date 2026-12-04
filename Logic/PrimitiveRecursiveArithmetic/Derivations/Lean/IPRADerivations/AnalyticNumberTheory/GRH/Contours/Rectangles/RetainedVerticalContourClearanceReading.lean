import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearanceReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedMeshSchedule

/-! # Reading exact real-coordinate clearance for the retained root table -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalContourClearanceReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedHorizontalContourClearance (rootGapDenominator)
open RetainedVerticalContourClearance (realGapNumerator realGuard)
open RetainedHorizontalContourClearanceReading (read_ad read_shift_entry)
open RetainedSelectedMeshSchedule (safetyDenominator read_report_divisions)
open OneSidedLeftMesh (safetyRadius)
open QuarticTaylorCoefficientReading (eval_anchor)
open StandardArithmetic (holds_le holds_lt eval_add eval_mul eval_shift eval_succ)
open StandardGaussian (readGaussian readInteger readGaussian_represented)
open StandardGaussianFiniteFolds (eval_numeral)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open ComplexLogarithmRemainder (re)
open scoped Fm

variable {n : ℕ}

/-- The cleared real gap reads as the distance to the physical abscissa
at the same actual root occurrence used by the contour sampler. -/
theorem read_real_gap (J x S r : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    (termValue (realGapNumerator J x S r) e : ℝ)/termValue (rootGapDenominator S r) e =
      |(termValue x e : ℝ)/termValue S e-(physicalRoot r J e).re| := by
  let g := re (rawGaussian r)
  have hD : 0 < termValue (rawDen r) e := (holds_le _ _ e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))
  have raw : (readGaussian r e).re =
      ((termValue g.pos e : ℝ)-termValue g.neg e)/termValue (rawDen r) e := by
    simpa only [g,readInteger] using congrArg Complex.re
      (readGaussian_represented r (rawGaussian r) (rawDen r) e (raw_represents r) hD)
  have hre : (physicalRoot r J e).re =
      ((termValue g.pos e : ℝ)-termValue g.neg e)/termValue (rawDen r) e+
        (QuarticTaylorApproximation.anchor (termValue J e) : ℝ) := by
    simp only [physicalRoot,Complex.add_re,Complex.natCast_re,raw]
  have hs : (termValue S e : ℝ) ≠ 0 := by positivity
  have hd : (termValue (rawDen r) e : ℝ) ≠ 0 := by positivity
  rw [realGapNumerator,rootGapDenominator,read_ad,hre]
  simp only [eval_mul,eval_add,Nat.cast_mul,Nat.cast_add,eval_anchor]
  have positive : (0 : ℝ) < (termValue S e : ℝ)*termValue (rawDen r) e := by positivity
  conv_lhs => rw [← abs_of_pos positive,← abs_div]
  congr 1
  field_simp [hs,hd]
  ring

/-- A physical real clearance of the listed roots satisfies the literal
bounded object guard. -/
theorem real_guard_complete (R J x S A B : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) (hB : 0 < termValue B e)
    (hclear : ∀ i < termValue (length R) e,
      (termValue A e : ℝ)/termValue B e ≤
        |(termValue x e : ℝ)/termValue S e-(physicalRoot (entry R (num i)) J e).re|) :
    naturalTerms.Holds (realGuard R J x S A B) e := by
  unfold realGuard
  intro i hi
  let v : Fin (n+1) → ℕ := Fin.cases i e
  let r := entry (Syn.shift R) (var 0)
  have len : termValue (length (Syn.shift R)) v = termValue (length R) e := by
    rw [show length (Syn.shift R) = Syn.shift (length R) from by simp only [Syn.shift,subst_length],eval_shift]
  have i' := (holds_lt _ _ v).1 hi
  change i < termValue (length (Syn.shift R)) v at i'
  rw [len] at i'
  have hs : 0 < termValue (Syn.shift S) v := by rwa [eval_shift]
  have hd : (0 : ℝ) < termValue (rootGapDenominator (Syn.shift S) r) v := by
    have hr : 0 < termValue (rawDen r) v := (holds_le _ _ v).1
      (naturalTerms_sound (raw_den_positive (Γ := []) r) v (by simp))
    rw [rootGapDenominator,eval_mul]
    positivity
  have hb : (0 : ℝ) < termValue (Syn.shift B) v := by rw [eval_shift]; positivity
  have shifted : physicalRoot r (Syn.shift J) v = physicalRoot (entry R (num i)) J e := by
    simp only [physicalRoot,r,v,read_shift_entry,eval_shift]
  have ratio : (termValue (Syn.shift A) v : ℝ)/termValue (Syn.shift B) v ≤
      (termValue (realGapNumerator (Syn.shift J) (Syn.shift x) (Syn.shift S) r) v : ℝ)/
        termValue (rootGapDenominator (Syn.shift S) r) v := by
    rw [read_real_gap _ _ _ _ v hs,shifted]
    simpa only [v,eval_shift] using hclear i i'
  apply (holds_le _ _ v).2
  rw [eval_mul,eval_mul]
  have h := (div_le_div_iff₀ hb hd).1 ratio
  rw [_root_.mul_comm (termValue (realGapNumerator (Syn.shift J) (Syn.shift x) (Syn.shift S) r) v : ℝ)] at h
  exact_mod_cast h

/-- The report's exact safety radius produces the original real guard. -/
theorem report_real_guard (R J x S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e)
    (hclear : ∀ i < termValue (length R) e, safetyRadius (termValue (length R) e) ≤
      |(termValue x e : ℝ)/termValue S e-(physicalRoot (entry R (num i)) J e).re|) :
    naturalTerms.Holds (realGuard R J x S one (safetyDenominator R)) e := by
  have hG : 0 < termValue (safetyDenominator R) e := by
    simp only [safetyDenominator,eval_mul,eval_numeral,eval_succ]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  apply real_guard_complete R J x S one (safetyDenominator R) e hS hG
  intro i hi
  have hw : termValue (one : PTm n) e = 1 := rfl
  rw [hw,Nat.cast_one,(read_report_divisions R J zero zero e).2.2]
  exact hclear i hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalContourClearanceReading
