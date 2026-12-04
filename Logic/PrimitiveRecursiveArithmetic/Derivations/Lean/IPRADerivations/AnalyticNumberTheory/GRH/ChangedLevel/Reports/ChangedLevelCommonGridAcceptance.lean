import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelCommonResolution
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelInflatedGridMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance

/-! # The literal retained grid at a single resolution for all divisors -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonGridAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelCommonResolution (resolution)
open ChangedLevelInflatedGridMargin (gridInput input_at_divisor_vertex)
open ChangedLevelStoredMargin (strip)
open GeneratedExponentTables (count block)
open GeneratedVertexNormSamples (samples vertexSamples)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexMargin (activeVertexContext liftGrid)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)

ipra_subst resolution [
  ChangedLevelUniformStoredMargin.resolution, ChangedLevelUniformStoredMargin.stage,
  ChangedLevelUniformStoredMargin.precision, ChangedLevelUniformStoredError.cost,
  ChangedLevelStoredMargin.denominator, GeneratedExponentTables.subst_count,
  RetainedTaylorEvaluationName.subst_clock, GaussianRootSchedule.subst_binaryLength,
  GaussianCoefficientNameBounds.subst_unit, ChangedLevelScheduledQuotientError.uniformCost,
  ChangedLevelScheduledPrimeError.storedCostWithCap, RetainedTaylorUniformValueBound.subst_cap,
  ChangedLevelCorrectionName.subst_radius, ChangedLevelStoredEulerCorrection.cost,
  ChangedLevelEulerFactorName.radius, LocalEulerNamedCorrectionComparison.subst_rowCost]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the inflated margin to the original nonprincipal bit at any
shared resolution above the common floor. -/
theorem packet_accepts_at_resolution (q Q r J K L H D A B P C : PTm n)
    (hpay : Γ ⊢[PRAAx] le (resolution Q K B P) D)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hL : Γ ⊢[PRAAx] le one L) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hg : Γ ⊢[PRAAx] gridInput Q K L H D A B P C) :
    let row := entry (block q) r
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one := by
  let Δ := activeVertexContext q L H D Γ
  let S := denominatorT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D)
  have hp' : Δ ⊢[PRAAx] le (resolution (liftGrid Q) (liftGrid K) (liftGrid B) (liftGrid P)) (liftGrid D) := by
    simpa only [liftGrid, Syn.shift, subst_resolution]
      using (Order.shift_le (Order.shift_le hpay)).wk.wk.wk
  have hsLift : liftGrid (denominatorT q L H D) = S := by
    simp only [S, liftGrid, Syn.shift, PrincipalRightGridFormula.subst_denominatorT]
  have hq' : Δ ⊢[PRAAx] le one (liftGrid q) := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk
  have hQ' : Δ ⊢[PRAAx] le one (liftGrid Q) := (Order.shift_one_le (Order.shift_one_le hQ)).wk.wk.wk
  have hd' : Δ ⊢[PRAAx] dvd (liftGrid q) (liftGrid Q) := (Gcd.shift_dvd (Gcd.shift_dvd hd)).wk.wk.wk
  have hr' : Δ ⊢[PRAAx] lt (liftGrid r) (count (liftGrid q)) := by
    simpa only [liftGrid, Syn.shift, GeneratedExponentTables.subst_count]
      using (Order.shift_lt (Order.shift_lt hr)).wk.wk.wk
  have hJK' : Δ ⊢[PRAAx] le (liftGrid J) (liftGrid K) := (Order.shift_le (Order.shift_le hJK)).wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le one (liftGrid L) := (Order.shift_one_le (Order.shift_one_le hL)).wk.wk.wk
  have hJ' : Δ ⊢[PRAAx] le (liftGrid H) (liftGrid J+num 8) := by
    simpa only [liftGrid, Syn.shift, PTm.subst_add, PTm.subst_num]
      using (Order.shift_le (Order.shift_le hJ)).wk.wk.wk
  have hK' : Δ ⊢[PRAAx] le (liftGrid H) (liftGrid K+num 8) := by
    simpa only [liftGrid, Syn.shift, PTm.subst_add, PTm.subst_num]
      using (Order.shift_le (Order.shift_le hK)).wk.wk.wk
  have hD' := le_trans (ChangedLevelCommonResolution.resolution_positive _ _ _ _) hp'
  have hS : Δ ⊢[PRAAx] le one S := PrincipalRightGridFormula.denominator_positive _ _ _ _ hq' hL' hD'
  have firstLift : liftGrid (firstT q L H D) = firstT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D) := by
    simp only [liftGrid, Syn.shift, PrincipalRightGridFormula.subst_firstT]
  have rightLift : liftGrid (succ (num 4*denominatorT q L H D)) = succ (num 4*S) := by
    simp only [liftGrid, Syn.shift, ConciseIPRA.PTm.subst_succ, PTm.subst_mul, PTm.subst_num,
      S, PrincipalRightGridFormula.subst_denominatorT]
  have rowLift : liftGrid (succ (two*H*denominatorT q L H D)) = succ (two*liftGrid H*S) := by
    simp only [liftGrid, Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, PTm.subst_mul,
      S, PrincipalRightGridFormula.subst_denominatorT]
  have hleft : Δ ⊢[PRAAx] le (firstT (liftGrid q) (liftGrid L) (liftGrid H) (liftGrid D)) (var 1) :=
    firstLift ▸ (Prf.hyp0 : Δ ⊢[PRAAx] le (liftGrid (firstT q L H D)) (var 1))
  have column : Δ ⊢[PRAAx] lt (var 1) (succ (num 4*S)) :=
    rightLift ▸ (hyp2 : Δ ⊢[PRAAx] lt (var 1) (liftGrid (succ (num 4*denominatorT q L H D))))
  have hright := Order.le_of_lt_succ column
  have row : Δ ⊢[PRAAx] lt (var 0) (succ (two*liftGrid H*S)) :=
    rowLift ▸ (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 0) (liftGrid (succ (two*H*denominatorT q L H D))))
  have htop : Δ ⊢[PRAAx] le (var 0) (two*(S*liftGrid H)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Order.le_of_lt_succ row)
  have left := PrincipalRightGridFormula.denominator_le_of_active _ _ _ _ _ hleft
  have h2 : Δ ⊢[PRAAx] le two (num 8) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right two (num 6))
  have hs : Δ ⊢[PRAAx] strip (liftGrid J) (liftGrid K) S (liftGrid H) (var 1) (var 0) :=
    .andI hS (.andI (le_trans left (mul_le_mul_right _ h2))
      (.andI hright (.andI htop (.andI hJ' hK'))))
  have hg' : Δ ⊢[PRAAx] gridInput (liftGrid Q) (liftGrid K) (liftGrid L) (liftGrid H)
      (liftGrid D) (liftGrid A) (liftGrid B) (liftGrid P) (liftGrid C) := by
    simpa only [liftGrid, Fm.shift, Syn.shift, ChangedLevelInflatedGridMargin.subst_gridInput]
      using hg.shift.shift.wk.wk.wk
  have hprod := input_at_divisor_vertex (liftGrid q) (liftGrid Q) (liftGrid K) (liftGrid L) (liftGrid H)
    (liftGrid D) (liftGrid A) (liftGrid B) (liftGrid P) (liftGrid C) (var 1) (var 0)
    hg' hq' hQ' hd' hS hleft hright htop
  have threshold := ChangedLevelCommonResolution.stored_threshold_at (liftGrid q) (liftGrid Q)
    (liftGrid r) (liftGrid J) (liftGrid K) S (liftGrid H) (var 1) (var 0) (liftGrid A) (liftGrid B)
    (liftGrid P) (liftGrid C) (liftGrid D) hq' hQ' hd' hr' hJK' hs hp' hprod
  let thresholdAt (s : PTm (n+2)) : Fm PTm (n+2) :=
    rationalLE (normalize (ZT.ofNat one) (liftGrid D*liftGrid D))
      (entry (samples (liftGrid q) (liftGrid J) (samplingPrecisionT (liftGrid D))
         (centeredVertex (liftGrid J) s (liftGrid H) (var 1) (var 0))) (succ (liftGrid r)))
  have actual : Δ ⊢[PRAAx] thresholdAt (liftGrid (denominatorT q L H D)) :=
    congrArg thresholdAt hsLift.symm ▸ threshold
  exact GeneratedChangedLevelMargin.packet_accepts_of_stored_threshold q J L H D r hr actual

/-- A supplied margin for the actual inflated grid implies the original
acceptance bit for every live retained packet of every positive divisor.
The divisor and inflated grid share a single resolution. -/
theorem packet_accepts (q Q r J K L H A B P C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hL : Γ ⊢[PRAAx] le one L) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hg : Γ ⊢[PRAAx] gridInput Q K L H (resolution Q K B P) A B P C) :
    let D := resolution Q K B P
    let row := entry (block q) r
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one :=
  packet_accepts_at_resolution q Q r J K L H (resolution Q K B P) A B P C (le_refl _)
    hq hQ hd hr hJK hL hJ hK hg

/-- Apply the same transfer to the exact counted-resolution checker at
one report cutoff, with the requisite budget at that resolution. -/
theorem counted_packet_accepts (q Q r K N y A B P C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hJK : Γ ⊢[PRAAx] le (reportJT q y) K)
    (hpay : Γ ⊢[PRAAx] le (resolution Q K B P) (resolutionT q (reportLT N) (reportJT q y+num 8)))
    (hg : Γ ⊢[PRAAx] gridInput Q K (reportLT N) (reportJT q y+num 8)
      (resolutionT q (reportLT N) (reportJT q y+num 8)) A B P C) :
    let row := entry (block q) r
    Γ ⊢[PRAAx] nonprincipalAt (sndT row) q (fstT row) N y ≐ one :=
  packet_accepts_at_resolution q Q r (reportJT q y) K (reportLT N) (reportJT q y+num 8)
    (resolutionT q (reportLT N) (reportJT q y+num 8)) A B P C hpay hq hQ hd hr hJK
    (QuarticTaylorBudgets.strictBinaryLength_positive _) (le_refl _) (add_le_add_right _ hJK) hg

/-- The conditional scan theorem is closed in the object theory. -/
theorem packet_accepts_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let q := var 0
     let Q := var 1
     let r := var 2
     let J := var 3
     let K := var 4
     let L := var 5
     let H := var 6
     let A := var 7
     let B := var 8
     let P := var 9
     let C := var 10
     let D := resolution Q K B P
     let row := entry (block q) r
     ((le one q ⋏ le one Q ⋏ dvd q Q) ⋏ (lt r (count q) ⋏ le J K) ⋏
       (le one L ⋏ le H (J+num 8) ⋏ le H (K+num 8))) ⟶
     gridInput Q K L H D A B P C ⟶
       RightGridAcceptance.nonprincipalBit (sndT row) q (fstT row) J L H D ≐ one) :=
  closeUniv 11 (.impI (.impI (packet_accepts _ _ _ _ _ _ _ _ _ _ _
    Prf.hyp1.andE₁.andE₁ Prf.hyp1.andE₁.andE₂.andE₁ Prf.hyp1.andE₁.andE₂.andE₂
    Prf.hyp1.andE₂.andE₁.andE₁ Prf.hyp1.andE₂.andE₁.andE₂
    Prf.hyp1.andE₂.andE₂.andE₁ Prf.hyp1.andE₂.andE₂.andE₂.andE₁
    Prf.hyp1.andE₂.andE₂.andE₂.andE₂ Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonGridAcceptance
