import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearanceReading

/-! # Read the actual signed bin mask and real clearance -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedBinReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_cases)
open GaussianRationalL1 (rawDen raw_den_positive)
open OneSidedLeftMesh (safetyRadius)
open OneSidedRadiusChoice (radiusChoice)
open QuarticTaylorContour (bottom)
open RetainedCenteredRadiusMark (distanceSquareAt radiusSquareAt)
open RetainedHorizontalContourClearance (rootGapDenominator)
open RetainedHorizontalContourFoldReading (read_centered_point)
open RetainedHorizontalContourKernelReading (horizontalPoint)
open RetainedHorizontalCostDiskMask (read_cleared_disk_comparison)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinMask (diskBit data dataTable mask mask_at data_at radius_table_at)
open RetainedLeftComputedBinMask (radiusTable radius_table_in_range)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedSelectedMeshSchedule (safetyDenominator read_report_divisions)
open RetainedVerticalContourClearance (realGuard realGapNumerator real_guard_at)
open RetainedVerticalContourClearanceReading (read_real_gap)
open StandardArithmetic (eval_add eval_mul eval_succ eval_two eval_zero holds_lt holds_le eval_eq_single)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm

variable {n : ℕ}

private theorem eval_one (e : Fin n → ℕ) : termValue one e = 1 := rfl

/-- The bin center uses the original signed ordinate and the full report anchor. -/
theorem read_bin_center (J j : PTm n) (top : Bool) (e : Fin n → ℕ) :
    physicalRoot (binCenter J j top) J e = ⟨2,bottom (termValue j e,top)+1/2⟩ := by
  have ht : 0 < termValue (two : PTm n) e := by rw [eval_two]; decide
  unfold physicalRoot binCenter
  rw [read_centered_point _ _ _ _ _ e ht]
  rw [sub_add_cancel]
  cases top <;> apply Complex.ext <;>
    simp only [horizontalPoint,ComplexQuarticTableReading.imaginaryArgument,bottom,Bool.false_eq_true,if_true,if_false,
      eval_numeral,eval_zero,eval_two,eval_one,eval_add,eval_mul,Nat.cast_zero,Nat.cast_one,
      Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,zero_sub,sub_zero] <;> ring

private theorem read_binary (x : PTm n) (e : Fin n → ℕ)
    (proof : ([] : List (Fm PTm n)) ⊢[PRAAx] x ≐ zero ⋎ x ≐ one) :
    termValue x e = 0 ∨ termValue x e = 1 := by
  have raw := naturalTerms_sound proof e (by simp)
  change termValue x e = termValue zero e ∨ termValue x e = termValue one e at raw
  rwa [eval_zero,eval_one] at raw

/-- The literal bit is exactly the strict selected disk comparison. -/
theorem read_disk_bit (R c a r J : PTm n) (e : Fin n → ℕ) :
    termValue (diskBit R c a r) e = 1 ↔
      ‖physicalRoot c J e-physicalRoot r J e‖ < radiusChoice (termValue (length R) e) (termValue a e) := by
  have hdiff : readGaussian c e-readGaussian r e = physicalRoot c J e-physicalRoot r J e := by
    rw [physicalRoot,physicalRoot]
    abel
  simpa only [diskBit,hdiff] using (read_cleared_disk_comparison R c a r e).1

/-- Read the chosen radius and bit of the same original table occurrence. -/
theorem read_computed_bin_mask (J R : PTm n) (j i : ℕ) (top : Bool) (e : Fin n → ℕ)
    (hj : j ≤ termValue J e) :
    let A := radiusTable J R top
    let p := dataTable J R A top
    let a := entry A (num j)
    let r := entry R (num i)
    let center : ℂ := ⟨2,bottom (j,top)+1/2⟩
    let bit := termValue (inst2 mask (num i) (entry p (num j))) e
    termValue a e ≤ termValue (length R) e ∧
      (bit = 0 ∨ bit = 1) ∧
      (bit = 1 ↔ ‖center-physicalRoot r J e‖ < radiusChoice (termValue (length R) e) (termValue a e)) := by
  intro A p a r center bit
  let live := lt (num j) (succ J)
  have hLive : naturalTerms.Holds live e := (holds_lt (num j) (succ J) e).2 (by
    simpa only [eval_numeral,eval_succ] using Nat.lt_succ_of_le hj)
  let c := binCenter J (num j) top
  have ep : [live] ⊢[PRAAx] entry p (num j) ≐ data R c a := data_at J R A (num j) top Prf.hyp0
  have maskRead : [live] ⊢[PRAAx] inst2 mask (num i) (entry p (num j)) ≐ diskBit R c a r :=
    (congrInst2 mask (.eqRefl _) ep).eqTrans (mask_at R c a (num i))
  have bitEq := eval_eq_single e hLive maskRead
  have ha := radius_table_at (Γ := [live]) J R A (num j) (radius_table_in_range J R top) Prf.hyp0
  have within := (holds_le a (length R) e).1 (naturalTerms_sound ha e (by simp [hLive]))
  have raw := read_binary (diskBit R c a r) e (lt_bit_cases (distanceSquareAt c R r) (radiusSquareAt c R a r))
  change bit = termValue (diskBit R c a r) e at bitEq
  have geometry := read_disk_bit R c a r J e
  have hc : physicalRoot c J e = center := by simpa only [c,center,eval_numeral] using read_bin_center J (num j) top e
  rw [hc] at geometry
  exact ⟨within,by rwa [bitEq],by rwa [bitEq]⟩

/-- Read the object real guard in the direction needed by the
logarithmic derivative estimate. -/
theorem read_report_real_guard (R J x S : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) (h : naturalTerms.Holds (realGuard R J x S one (safetyDenominator R)) e)
    (i : ℕ) (hi : i < termValue (length R) e) :
    safetyRadius (termValue (length R) e) ≤
      |(termValue x e : ℝ)/termValue S e-(physicalRoot (entry R (num i)) J e).re| := by
  let l := lt (num i) (length R)
  let g := realGuard R J x S one (safetyDenominator R)
  let r := entry R (num i)
  let D := rootGapDenominator S r
  let G := safetyDenominator R
  let L := realGapNumerator J x S r
  have hl : naturalTerms.Holds l e := (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hi)
  have object := real_guard_at (Γ := [l,g]) R J x S one G (num i) Prf.hyp1 Prf.hyp0
  have order := (holds_le (one*D) (G*L) e).1 (naturalTerms_sound object e (by simp [hl,g,h]))
  simp only [eval_mul,eval_one,Nat.one_mul] at order
  have hD : 0 < termValue D e := by
    have hr : 0 < termValue (rawDen r) e := (holds_le one _ e).1
      (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))
    simpa only [D,rootGapDenominator,eval_mul] using Nat.mul_pos hS hr
  have hG : 0 < termValue G e := by
    simp only [G,safetyDenominator,eval_mul,eval_numeral,eval_succ]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  have cut : (1 : ℝ)/termValue G e ≤ (termValue L e : ℝ)/termValue D e := by
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hG) (Nat.cast_pos.mpr hD)).2
    rw [_root_.one_mul,_root_.mul_comm (termValue L e : ℝ)]
    exact_mod_cast order
  rw [(read_report_divisions R J zero zero e).2.2,read_real_gap J x S r e hS] at cut
  exact cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedBinReading
