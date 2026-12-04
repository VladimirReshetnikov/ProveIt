import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Advance the bounded zero invariant for the same original column
through the actual paid elimination step. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnStage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive subst_smithColumnLive)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_row_bound zero_column_digit_bound
  zero_column_hyp smith_zero_column_intro smith_zero_column_reflect smith_zero_column_bit_at_width
  smithKilledColumn subst_smithKilledColumn)
open HeckeColengthSmithKilledColumns (smithZeroColumn)
open HeckeColengthSmithRunningKilled (monic_smith_paid_running_killed_step_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

set_option autoImplicit false
set_option maxHeartbeats 920000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Advance the literal missing-column invariant under the same original
paid determinant, on the same computed projection matrix. -/
theorem monic_smith_paid_killed_column_step (p D S A n U H W t j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U t j) →
    (Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U (succ t) j) := by
  intro cap q C P input paid prev
  refine .impI ?_
  let absent := neg (smithColumnLive P C p cap A n U (succ t) j)
  let Δ₀ := absent :: Γ
  let d := width P
  let next := smithElimination P C p cap A n U (succ t)
  let w := smithStateField next 1
  let nextB := smithBasisPrefix P C p cap A n U (succ t)
  let nextOrig := residueMatrixProductRect P C nextB A n n
  refine (smith_zero_column_reflect d nextOrig w j).iffMpr (smith_zero_column_intro d nextOrig w j ?_)
  let Δ := zeroColumnContext d w Δ₀
  let p' := shiftTwo p
  let D' := shiftTwo D
  let S' := shiftTwo S
  let H' := shiftTwo H
  let W' := shiftTwo W
  let cap' := succ H'
  let q' := pw p' cap'
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
  let P' := rawPacketFromTensor q' D' C' S'
  let t' := shiftTwo t
  let A' := shiftTwo A
  let n' := shiftTwo n
  let U' := shiftTwo U
  let j' := shiftTwo j
  let d' := width P'
  let state' := smithElimination P' C' p' cap' A' n' U' t'
  let w' := smithStateField state' 1
  let m := pred w'
  let next' := smithElimination P' C' p' cap' A' n' U' (succ t')
  let B := smithBasisPrefix P' C' p' cap' A' n' U' t'
  let orig := residueMatrixProductRect P' C' B A' n' n'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  have hw : Δ ⊢[PRAAx] smithStateField next' 1 ≐ m :=
    (smith_elimination_width P' C' p' cap' A' n' U' (succ t')).eqTrans
      ((monus_succ n' t').eqTrans (congrPred (smith_elimination_width P' C' p' cap' A' n' U' t').eqSymm))
  have hi : Δ ⊢[PRAAx] lt i m := by
    refine lt_congr (.eqRefl i) hw ?_
    simpa only [Δ, i, d, w, next, P, C, cap, q, next', P', C', p', H', cap', A', n', U', q', D', S', t',
      shiftTwo, Syn.shift, subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
      zero_column_row_bound (Γ := Δ₀) d w
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P, C, P', C', cap, q, p', H', cap', q', D', S', shiftTwo, Syn.shift, width,
      subst_sndT, subst_fstT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using zero_column_digit_bound (Γ := Δ₀) d w
  have prime' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [p', shiftTwo, Fm.shift, Syn.shift, subst_le, subst_ap1, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp (Γ := Δ₀) d w hpc.wk
  have degree' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftTwo, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp (Γ := Δ₀) d w hD.wk
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [p', D', shiftTwo, Fm.shift, Syn.shift, subst_lt, subst_firstMonicIrreducibleWord, pw, subst_ap2] using
      zero_column_hyp (Γ := Δ₀) d w found.wk
  have live' : Δ ⊢[PRAAx] lt t' n' := by
    simpa only [t', n', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp (Γ := Δ₀) d w live.wk
  have hj' : Δ ⊢[PRAAx] lt j' n' := by
    simpa only [j', n', shiftTwo, Fm.shift, Syn.shift, subst_lt] using zero_column_hyp (Γ := Δ₀) d w hj.wk
  have can' : Δ ⊢[PRAAx] smithCanonicalBit (modulus P') d' A' n' ≐ one := by
    simpa only [P, C, q, cap, P', C', p', H', cap', A', n', d', q', D', S', shiftTwo, Fm.shift, Syn.shift, Fm.subst_eq,
      subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp (Γ := Δ₀) d w input.wk
  have pay' : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H'
      (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
    simpa only [P, C, q, cap, P', C', p', H', cap', A', n', U', W', q', D', S', shiftTwo, Fm.shift, Syn.shift,
      subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp (Γ := Δ₀) d w paid.wk
  have prev' : Δ ⊢[PRAAx] smithKilledColumn P' C' p' cap' A' n' U' t' j' := by
    simpa only [P, C, q, cap, P', C', p', H', cap', A', n', U', q', D', S', t', j', shiftTwo, Fm.shift, Syn.shift,
      subst_smithKilledColumn, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using zero_column_hyp (Γ := Δ₀) d w prev.wk
  have gone : Δ ⊢[PRAAx] neg (smithColumnLive P' C' p' cap' A' n' U' (succ t') j') := by
    simpa only [absent, P, C, q, cap, P', C', p', H', cap', A', n', U', q', D', S', t', j', shiftTwo, Fm.shift, Syn.shift,
      subst_neg, subst_smithColumnLive, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using zero_column_hyp d w (Prf.hyp0 : Δ₀ ⊢[PRAAx] absent)
  have carry : Δ ⊢[PRAAx] neg (smithColumnLive P' C' p' cap' A' n' U' t' j') ⟶ smithZeroColumn d' orig (succ m) j' := by
    refine .impI (smith_zero_column_bit_at_width d' orig w' (succ m) j' ?_ (prev'.wk.impE Prf.hyp0))
    exact (smith_elimination_width_succ P' C' p' cap' A' n' U' t' live').wk
  have step := monic_smith_paid_running_killed_step_at p' D' S' A' n' U' H' W' t' i j' l prime' degree' found' live'
    hj' can' pay' carry gone hi hl
  simpa only [Δ, i, l, P, C, q, cap, nextB, nextOrig, P', C', p', H', cap', A', n', U', q', D', S', t', j',
    shiftTwo, Syn.shift, subst_cell, subst_entry, subst_residueMatrixProductRect, subst_smithBasisPrefix,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
    ConciseIPRA.PTm.subst_succ] using step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnStage
