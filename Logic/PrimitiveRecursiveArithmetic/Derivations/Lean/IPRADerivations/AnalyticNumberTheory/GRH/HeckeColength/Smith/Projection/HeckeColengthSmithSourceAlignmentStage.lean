import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaidStage
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithRunningAlignment

/-! The exact active projection property is a bounded invariant and
advances using the original determinant payment. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentStage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound matrix_entry_hyp)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField smithState)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixCells smithMatrixMinimum subst_smithMatrixCells subst_smithMatrixMinimum)
open HeckeColengthSmithPaidStage (monic_smith_paid_stage_guards)
open HeckeColengthSmithRunningAlignment (monic_smith_running_alignment_step_at)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree subst_activeColumnsAgree
  activeColumnsAgreeBit subst_activeColumnsAgreeBit active_columns_agree_intro active_columns_agree_reflect)
open HeckeColengthSmithSourceColumns (smithColumnPrefix subst_smithColumnPrefix)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Test the actual basis projection against the current active source matrix. -/
def smithSourceAlignmentBit (P C p H A n U t : PTm k) : PTm k :=
  let state := smithElimination P C p H A n U t
  let B := smithBasisPrefix P C p H A n U t
  let cols := smithColumnPrefix P C p H A n U t
  let orig := residueMatrixProductRect P C B A n n
  activeColumnsAgreeBit (modulus P) (width P) (smithStateField state 0) orig cols (smithStateField state 1)

ipra_subst smithSourceAlignmentBit [subst_activeColumnsAgreeBit, subst_smithBasisPrefix, subst_smithElimination,
  subst_smithColumnPrefix, subst_smithStateField, subst_residueMatrixProductRect, modulus, width, subst_fstT, subst_sndT]

private theorem agree_at_width (Q d M origin cols x y : PTm k) (w : Γ ⊢[PRAAx] x ≐ y)
    (old : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M origin cols x ≐ one) :
    Γ ⊢[PRAAx] activeColumnsAgree Q d M origin cols y := by
  have eq : Γ ⊢[PRAAx] activeColumnsAgreeBit Q d M origin cols y ≐ activeColumnsAgreeBit Q d M origin cols x := by
    ipra_congr (activeColumnsAgreeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl Q, .eqRefl d, .eqRefl M, .eqRefl origin, .eqRefl cols, w.eqSymm]
  exact (active_columns_agree_reflect Q d M origin cols y).iffMp (eq.eqTrans old)

/-- The original determinant payment and the prior active projection
certificate imply the next computed certificate. The basis and its
column word are both read directly from their literal recurrences. -/
theorem monic_smith_paid_source_alignment_step (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (live : Γ ⊢[PRAAx] lt t n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U t ≐ one) →
    (Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U (succ t) ≐ one) := by
  intro cap q C P input paid prev
  let state := smithElimination P C p cap A n U t
  let next := smithElimination P C p cap A n U (succ t)
  let Q := modulus P
  let d := width P
  let w := smithStateField next 1
  let nextB := smithBasisPrefix P C p cap A n U (succ t)
  let nextCols := smithColumnPrefix P C p cap A n U (succ t)
  let nextOrig := residueMatrixProductRect P C nextB A n n
  refine (active_columns_agree_reflect Q d (smithStateField next 0) nextOrig nextCols w).iffMpr
    (active_columns_agree_intro Q d (smithStateField next 0) nextOrig nextCols w ?_)
  let Δ := matrixEntryContext d w Γ
  let p' := shiftThree p
  let D' := shiftThree D
  let S' := shiftThree S
  let H' := shiftThree H
  let cap' := succ H'
  let q' := pw p' cap'
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
  let P' := rawPacketFromTensor q' D' C' S'
  let t' := shiftThree t
  let A' := shiftThree A
  let n' := shiftThree n
  let U' := shiftThree U
  let Q' := modulus P'
  let d' := width P'
  let state' := smithElimination P' C' p' cap' A' n' U' t'
  let next' := smithElimination P' C' p' cap' A' n' U' (succ t')
  let M := smithStateField state' 0
  let m := pred (smithStateField state' 1)
  let cols := smithColumnPrefix P' C' p' cap' A' n' U' t'
  let B := smithBasisPrefix P' C' p' cap' A' n' U' t'
  let orig := residueMatrixProductRect P' C' B A' n' n'
  let i : PTm (k+3) := var 1
  let j : PTm (k+3) := var 2
  let l : PTm (k+3) := var 0
  have hw : Δ ⊢[PRAAx] smithStateField next' 1 ≐ m :=
    (smith_elimination_width P' C' p' cap' A' n' U' (succ t')).eqTrans
      ((monus_succ n' t').eqTrans (congrPred (smith_elimination_width P' C' p' cap' A' n' U' t').eqSymm))
  have hi : Δ ⊢[PRAAx] lt i m := by
    refine lt_congr (.eqRefl i) hw ?_
    simpa only [Δ, i, d, w, next, P, C, cap, q, next', P', C', p', H', cap', A', n', U', q', D', S', t',
      shiftThree, Syn.shift, subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
      matrix_entry_column_bound (Γ := Γ) d w
  have hj : Δ ⊢[PRAAx] lt j m := by
    refine lt_congr (.eqRefl j) hw ?_
    simpa only [Δ, j, d, w, next, P, C, cap, q, next', P', C', p', H', cap', A', n', U', q', D', S', t',
      shiftThree, Syn.shift, subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using
      matrix_entry_row_bound (Γ := Γ) d w
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P, C, P', C', cap, q, p', H', cap', q', D', S', shiftThree, Syn.shift, width,
      subst_sndT, subst_fstT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using matrix_entry_digit_bound (Γ := Γ) d w
  have prime' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [p', shiftThree, Fm.shift, Syn.shift, subst_le, subst_ap1, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp d w hpc
  have degree' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftThree, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp d w hD
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [p', D', shiftThree, Fm.shift, Syn.shift, subst_lt, subst_firstMonicIrreducibleWord, pw, subst_ap2] using
      matrix_entry_hyp d w found
  have live' : Δ ⊢[PRAAx] lt t' n' := by
    simpa only [t', n', shiftThree, Fm.shift, Syn.shift, subst_lt] using matrix_entry_hyp d w live
  have guards := monic_smith_paid_stage_guards p D S A n U H W t hpc hD found live input paid
  have certs : Δ ⊢[PRAAx] divisibleSourceColumn Q' d' one (smithMatrixCells M (succ m)) (succ m*succ m) ⋏
      lt (smithMatrixMinimum p' cap' d' M (succ m)) cap' := by
    simpa only [state, M, m, state', Q', d', P', C', cap, q, cap', q', p', D', S', A', n', U', H', t', shiftThree,
      Fm.shift, Syn.shift, Fm.subst_and, subst_divisibleSourceColumn, subst_smithMatrixCells, subst_smithMatrixMinimum,
      subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, subst_lt, modulus, width, subst_fstT, subst_sndT, pw, subst_ap2,
      PTm.subst_mul, PTm.subst_pred, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp d w guards
  have prev' : Δ ⊢[PRAAx] smithSourceAlignmentBit P' C' p' cap' A' n' U' t' ≐ one := by
    simpa only [P, C, q, cap, P', C', p', H', cap', A', n', U', q', D', S', t', shiftThree, Fm.shift, Syn.shift,
      Fm.subst_eq, subst_smithSourceAlignmentBit, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      matrix_entry_hyp d w prev
  have old := agree_at_width Q' d' M orig cols (smithStateField state' 1) (succ m)
    (smith_elimination_width_succ P' C' p' cap' A' n' U' t' live') prev'
  have step := monic_smith_running_alignment_step_at p' D' S' A' n' U' H' t' i j l prime' degree' found' live'
    certs.andE₂ certs.andE₁ old hi hj hl
  have result := congrAp2 remF step (.eqRefl Q')
  simpa only [Δ, i, j, l, Q, P, C, q, cap, next, nextB, nextCols, nextOrig, next', Q', C', P', q', D', S', p',
    H', cap', A', n', U', t', shiftThree, Syn.shift, modulus, subst_fstT, subst_cell, subst_entry, rem,
    subst_residueMatrixProductRect, subst_smithBasisPrefix, subst_smithColumnPrefix, subst_smithElimination,
    subst_smithStateField, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw,
    subst_ap2, ConciseIPRA.PTm.subst_succ] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentStage
