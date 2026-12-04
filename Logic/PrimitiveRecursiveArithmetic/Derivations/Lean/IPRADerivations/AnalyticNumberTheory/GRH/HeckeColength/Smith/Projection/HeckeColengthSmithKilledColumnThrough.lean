import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnStage

/-! For every bounded stage, an actual missing original column is
zero on the computed surviving basis rows. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnThrough

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithActiveColumnSearch (active_column_of_address)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithColumnHistory (smithColumnLive)
open HeckeColengthSmithElimination (smithElimination smithStateField smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant subst_smithStateDeterminant smithDeterminantPaid subst_smithDeterminantPaid)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithKilledColumnStage (monic_smith_paid_killed_column_step)
open HeckeColengthSmithKilledColumnTest (smithKilledColumn subst_smithKilledColumn smith_zero_column_reflect)
open HeckeColengthSmithKilledColumns (smithZeroColumn)
open HeckeColengthSmithSourceColumns (smithColumnPrefix smith_column_prefix_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 870000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem smith_initial_killed_column (P C p H A n U j : PTm k)
    (live : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] smithKilledColumn P C p H A n U zero j := by
  let w := smithStateField (smithElimination P C p H A n U zero) 1
  let cols := smithColumnPrefix P C p H A n U zero
  have size : Γ ⊢[PRAAx] w ≐ n :=
    (smith_elimination_width P C p H A n U zero).eqTrans (monus_zero n)
  have presence : Γ ⊢[PRAAx] smithColumnLive P C p H A n U zero j :=
    active_column_of_address cols w j j (lt_congr (.eqRefl j) size.eqSymm live)
      (smith_column_prefix_zero_at P C p H A n U j live)
  exact .impI (.botE _ (Prf.hyp0.impE presence.wk))

/-- At any actual stage the missing original column is zero in the
literal product of the surviving basis and the original matrix. -/
theorem monic_smith_paid_killed_column (p D S A n U H W N j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le N n)
    (hj : Γ ⊢[PRAAx] lt j n) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p cap A n U N
    let B := smithBasisPrefix P C p cap A n U N
    let orig := residueMatrixProductRect P C B A n n
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] neg (smithColumnLive P C p cap A n U N j)) →
    (Γ ⊢[PRAAx] smithZeroColumn (width P) orig (smithStateField state 1) j) := by
  intro cap q C P state B orig input paid absent
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let H' := Syn.shift H
  let W' := Syn.shift W
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let j' := Syn.shift j
  let cap' := succ H'
  let q' := pw p' cap'
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap' D')
  let P' := rawPacketFromTensor q' D' C' S'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := smithKilledColumn P' C' p' cap' A' n' U' t j'
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨⟨trivial, trivial⟩, trivial⟩) ?_ ?_
    · have init := smith_initial_killed_column P C p cap A n U j hj
      simpa only [I, t, p', D', S', H', A', n', U', j', cap', q', C', P', cap, q, C, P,
        subst_smithKilledColumn, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using init
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt t n' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have hp' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk.wk
      have hd' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have hf' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2] using (Order.shift_lt found).wk.wk
      have hj' : Δ ⊢[PRAAx] lt j' n' := (Order.shift_lt hj).wk.wk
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
      have step := monic_smith_paid_killed_column_step p' D' S' A' n' U' H' W' t j' hp' hd' hf' live hj'
        hcanon hpaid (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, t, p', D', S', H', A', n', U', j', cap', q', C', P',
        subst_smithKilledColumn, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  have complete : Γ ⊢[PRAAx] smithKilledColumn P C p cap A n U N j := by
    simpa only [I, t, p', D', S', H', A', n', U', j', cap', q', C', P', cap, q, C, P,
      subst_smithKilledColumn, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  exact (smith_zero_column_reflect (width P) orig (smithStateField state 1) j).iffMp (complete.impE absent)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithKilledColumnThrough
