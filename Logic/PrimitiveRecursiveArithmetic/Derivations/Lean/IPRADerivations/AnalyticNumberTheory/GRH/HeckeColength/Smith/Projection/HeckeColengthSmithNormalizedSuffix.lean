import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffix

/-! The first column of every live trailing principal square of the
literal normalized projection is cleared below its actual pivot. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedSuffix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueSuffix (residueSquareSuffix subst_residueSquareSuffix residue_square_suffix_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection subst_smithNormalizedProjection
  monic_smith_paid_normalized_subdiagonal_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Read the exact first-column vanishing guard for any bounded trailing
principal square of the actual normalized source projection. -/
theorem monic_smith_paid_normalized_suffix_clear (p D S A n U H W o m : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (size : Γ ⊢[PRAAx] le (o+succ m) n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let d := width P
    let N := smithNormalizedProjection P C p cap A n U
    let B := residueSquareSuffix N o (succ m)
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] clearedOutsidePivot B m zero zero d) := by
  intro cap q C P d N B input paid
  refine .allI (.impI (.impI (.allI (.impI ?_))))
  let row₁ : PTm (k+1) := var 0
  let row : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let lift₂ := fun a : PTm k => Syn.shift (Syn.shift a)
  let Λ₁ := lt row₁ (succ (Syn.shift m)) :: Γ.map Fm.shift
  let Λ := neg (row₁ ≐ Syn.shift zero) :: Λ₁
  let Δ := lt l (lift₂ d) :: Λ.map Fm.shift
  let p' := lift₂ p
  let H' := lift₂ H
  let D' := lift₂ D
  let S' := lift₂ S
  let A' := lift₂ A
  let n' := lift₂ n
  let U' := lift₂ U
  let W' := lift₂ W
  let o' := lift₂ o
  let m' := lift₂ m
  let cap' := succ H'
  let q' := pw p' cap'
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
  let P' := rawPacketFromTensor q' D' C' S'
  let d' := width P'
  let N' := smithNormalizedProjection P' C' p' cap' A' n' U'
  have old : Λ ⊢[PRAAx] lt row₁ (succ (Syn.shift m)) := Prf.hyp0.wk
  have rowLive : Δ ⊢[PRAAx] lt row (succ m') := by
    simpa only [Δ, row, m', row₁, lift₂, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
      ConciseIPRA.PTm.subst_succ] using (Order.shift_lt old).wk
  have row₁Away : Λ ⊢[PRAAx] neg (row₁ ≐ Syn.shift zero) := Prf.hyp0
  have rowAway : Δ ⊢[PRAAx] neg (row ≐ zero) := by
    simpa only [Δ, row, row₁, Fm.shift, Fm.subst_eq, subst_neg, Syn.shift, Syn.subst_var,
      Fin.succ_zero_eq_one, ConciseIPRA.PTm.subst_zero] using row₁Away.shift.wk
  have rowPositive : Δ ⊢[PRAAx] lt zero row := by
    refine .orE (Order.lt_or_gt_of_ne rowAway) ?_ Prf.hyp0
    exact lt_irrefl row _ (lt_of_lt_of_le Prf.hyp0 (zero_le row))
  have earlier : Δ ⊢[PRAAx] lt o' (o'+row) :=
    lt_congr (add_zero o') (.eqRefl _) (add_lt_left o' rowPositive)
  have bound : Δ ⊢[PRAAx] le (o' + succ m') n' := by
    simpa only [o', m', n', lift₂, Fm.shift, Syn.shift, subst_le, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using
      size.shift.wk.wk.shift.wk
  have hi := lt_of_lt_of_le (add_lt_left o' rowLive) bound
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, lift₂, d, d', P, P', C, C', q, q', cap, cap', p', H', D', S', width, Syn.shift,
      subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (lift₂ d))
  have prime : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [p', lift₂, Fm.shift, Syn.shift, subst_le, subst_ap1, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hpc.shift.wk.wk.shift.wk
  have degree : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', lift₂, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hD.shift.wk.wk.shift.wk
  have fit : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [p', D', lift₂, Fm.shift, Syn.shift, subst_lt, subst_firstMonicIrreducibleWord, pw, subst_ap2] using
      found.shift.wk.wk.shift.wk
  have can : Δ ⊢[PRAAx] smithCanonicalBit (modulus P') d' A' n' ≐ one := by
    simpa only [P, d, C, q, cap, P', d', C', q', cap', p', H', D', S', A', n', lift₂, Fm.shift, Syn.shift,
      Fm.subst_eq, subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using input.shift.wk.wk.shift.wk
  have pay : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H'
      (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
    simpa only [P, C, q, cap, P', C', q', cap', p', H', D', S', A', n', U', W', lift₂, Fm.shift, Syn.shift,
      subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using paid.shift.wk.wk.shift.wk
  have z := monic_smith_paid_normalized_subdiagonal_zero_at p' D' S' A' n' U' H' W' (o'+row) o' l
    prime degree fit earlier hi can pay hl
  have read := residue_square_suffix_at N' o' (succ m') row zero rowLive (Order.lt_succ_of_le (zero_le m'))
  have read' := read.eqTrans (entry_congr (.eqRefl (entry N' (o'+row))) (add_zero o'))
  simpa only [Δ, Λ, Λ₁, row, row₁, l, B, N, N', d, cap, P, C, q, P', C', q', cap', p', H', D', S',
    A', n', U', o', m', lift₂, Syn.shift, subst_cell, subst_entry, subst_residueSquareSuffix, subst_smithNormalizedProjection,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
    Syn.subst_var, Fin.succ_zero_eq_one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    (entry_congr read' (.eqRefl l)).eqTrans z

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedSuffix
