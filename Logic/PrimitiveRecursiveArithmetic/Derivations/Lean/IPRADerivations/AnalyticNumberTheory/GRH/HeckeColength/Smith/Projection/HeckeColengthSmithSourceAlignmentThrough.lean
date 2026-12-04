import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignmentStage
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceInitial

/-! Bounded induction connects every active source matrix to the
reconstructed projection of the same original marked matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentThrough

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination smithStateField smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree active_columns_agree_reflect)
open HeckeColengthSmithSourceAlignmentStage
  (smithSourceAlignmentBit subst_smithSourceAlignmentBit monic_smith_paid_source_alignment_step)
open HeckeColengthSmithSourceColumns (smithColumnPrefix)
open HeckeColengthSmithSourceInitial (monic_smith_source_alignment_zero)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every actual bounded stage reads the same active coordinates as
its reconstructed projection of the original matrix. The original paid
Smith input supplies the complete invariant with a single bounded induction. -/
theorem monic_smith_paid_source_alignment (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le N n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p cap A n U N
    let cols := smithColumnPrefix P C p cap A n U N
    let B := smithBasisPrefix P C p cap A n U N
    let orig := residueMatrixProductRect P C B A n n
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] activeColumnsAgree (modulus P) (width P) (smithStateField state 0) orig cols (smithStateField state 1)) := by
  intro cap q C P state cols B orig input paid
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let H' := Syn.shift H
  let W' := Syn.shift W
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let cap' := succ H'
  let q' := pw p' cap'
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
  let P' := rawPacketFromTensor q' D' C' S'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := smithSourceAlignmentBit P' C' p' cap' A' n' U' t ≐ one
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have cp : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁
        (le_base_pw (Order.lt_succ_of_le (zero_le H)))
      have coeff := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two cp)
      have init := monic_smith_source_alignment_zero q D (prescribedMonicWord p cap D) S p cap A n U cp hD coeff
      have bit : Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U zero ≐ one :=
        (active_columns_agree_reflect _ _ _ _ _ _).iffMpr init
      simpa only [I, t, p', D', S', H', A', n', U', cap', q', C', P', cap, q, C, P,
        Fm.subst_eq, subst_smithSourceAlignmentBit, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using bit
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt t n' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have hp' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk.wk
      have hd' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have hf' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2] using (Order.shift_lt found).wk.wk
      have hcanon : Δ ⊢[PRAAx] smithCanonicalBit (modulus P') (width P') A' n' ≐ one := by
        simpa only [p', D', S', H', A', n', cap', q', C', P', cap, q, C, P, Fm.shift, Syn.shift, Fm.subst_eq,
          subst_smithCanonicalBit, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
          modulus, width, subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using input.shift.wk.wk
      have hpaid : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H'
          (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
        simpa only [p', D', S', H', A', n', U', W', cap', q', C', P', cap, q, C, P, Fm.shift, Syn.shift,
          subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState,
          subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
          pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using paid.shift.wk.wk
      have step := monic_smith_paid_source_alignment_step p' D' S' A' n' U' H' W' t hp' hd' hf' live
        hcanon hpaid (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, t, p', D', S', H', A', n', U', cap', q', C', P',
        Fm.subst_eq, subst_smithSourceAlignmentBit, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  have closed : Γ ⊢[PRAAx] smithSourceAlignmentBit P C p cap A n U N ≐ one := by
    simpa only [I, t, p', D', S', H', A', n', U', cap', q', C', P', cap, q, C, P,
      Fm.subst_eq, subst_smithSourceAlignmentBit, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  exact (active_columns_agree_reflect (modulus P) (width P) (smithStateField state 0) orig cols
    (smithStateField state 1)).iffMp closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceAlignmentThrough
