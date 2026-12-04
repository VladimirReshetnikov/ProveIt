import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithAccumulatedDet
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidPivot

/-! Bounded induction preserves the actual determinant product over
every computed live Smith prefix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthPackedMinor (unitWord)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSmithPaidPivot (monic_paid_smith_pivot_strict)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithEliminationCanonical (stateCanonicalBit smith_elimination_canonical)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithElimination (smithAdvance smithElimination subst_smithElimination smithState
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixMinimum subst_smithMatrixMinimum)
open HeckeColengthSmithAccumulatedDet (monic_smith_advance_preserves_determinant)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual accumulated product times the determinant of the
actual current matrix, all in the same residue basis. -/
def smithStateDeterminant (P C U state : PTm k) : PTm k :=
  let Q := modulus P
  let T := productTable P C
  let d := width P
  productVector Q T d (smithStateField state 3)
    (residueDeterminant Q T d U (smithStateField state 0) (smithStateField state 1))

ipra_subst smithStateDeterminant [subst_productVector, subst_residueDeterminant, subst_smithStateField,
  subst_productTable, modulus, width, subst_fstT, subst_sndT]

private theorem state_determinant_congr (P C U : PTm k) {X Y : PTm k} (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateDeterminant P C U X ≐ smithStateDeterminant P C U Y := by
  ipra_congr (smithStateDeterminant (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl P, .eqRefl C, .eqRefl U, eq]

private def stateMinimum (P p H state : PTm k) : PTm k :=
  smithMatrixMinimum p H (width P) (smithStateField state 0) (smithStateField state 1)

ipra_subst stateMinimum [subst_smithMatrixMinimum, width, subst_fstT, subst_sndT, subst_smithStateField]

/-- At each earlier program state the computed minimum stays below
the exact packet precision. -/
def smithLivePrefix (P C p H A n U N : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt
    (stateMinimum (Syn.shift P) (Syn.shift p) (Syn.shift H)
      (smithElimination (Syn.shift P) (Syn.shift C) (Syn.shift p) (Syn.shift H)
        (Syn.shift A) (Syn.shift n) (Syn.shift U) (var 0))) (Syn.shift H))

ipra_subst smithLivePrefix [subst_stateMinimum, subst_smithElimination, subst_lt, Syn.subst_shift, Syn.shift_subst]

private theorem smith_live_prefix_at (P C p H A n U N i : PTm k)
    (hlive : Γ ⊢[PRAAx] smithLivePrefix P C p H A n U N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (stateMinimum P p H (smithElimination P C p H A n U i)) H := by
  have read : Γ ⊢[PRAAx] lt i N ⟶ lt (stateMinimum P p H (smithElimination P C p H A n U i)) H := by
    ipra_simpa_inst [smithLivePrefix, Fm.subst_imp, subst_lt, subst_stateMinimum, subst_smithElimination] using
      Prf.allE i hlive
  exact read.impE hi

/-- A residue multiplier pays a determinant budget at the same packet
precision. The right side is the literal constant-basis unit. -/
def smithDeterminantPaid (P C p H det W : PTm k) : Fm PTm k :=
  let Q := modulus P
  let d := width P
  productVector Q (productTable P C) d det W ≐ scalarVector Q d (pw p H) (unitVector P)

ipra_subst smithDeterminantPaid [subst_productVector, subst_scalarVector, subst_productTable, unitVector, unitWord,
  modulus, width, residueWordVector, subst_digitRows, subst_fstT, subst_sndT, pw, subst_ap2]

private theorem paid_determinant_congr (P C p H W : PTm k) {A B : PTm k} (eq : Γ ⊢[PRAAx] A ≐ B)
    (paid : Γ ⊢[PRAAx] smithDeterminantPaid P C p H B W) :
    Γ ⊢[PRAAx] smithDeterminantPaid P C p H A W := by
  have product : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) A W ≐
      productVector (modulus P) (productTable P C) (width P) B W := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _, .eqRefl _, .eqRefl _, eq, .eqRefl _]
  exact product.eqTrans paid

private theorem monic_smith_elimination_determinant_core (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithLivePrefix P C p (succ H) A n U N ⋎
      smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input canContinue
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let A' := Syn.shift A
  let n' := Syn.shift n
  let U' := Syn.shift U
  let H' := Syn.shift H
  let W' := Syn.shift W
  let cap := succ H'
  let q' := pw p' cap
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap D')
  let P' := rawPacketFromTensor q' D' C' S'
  let t : PTm (k+1) := var 0
  let state := smithElimination P' C' p' cap A' n' U' t
  let initial := smithStateDeterminant P C U (smithState A n zero U)
  let I : Fm PTm (k+1) := smithStateDeterminant P' C' U' state ≐ Syn.shift initial
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have ini := state_determinant_congr P C U (smith_elimination_zero (Γ := Γ) P C p (succ H) A n U)
      simpa only [I, state, initial, P', C', p', D', S', A', n', U', H', cap, q', P, C, q, t, Fm.subst_eq,
        subst_smithStateDeterminant, subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using ini
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      let Aq := smithStateField state 0
      let w := smithStateField state 1
      let m := pred w
      let e := smithStateField state 2
      let V := smithStateField state 3
      let Q := modulus P'
      let d := width P'
      let T := productTable P' C'
      have bound : Δ ⊢[PRAAx] le (Syn.shift N) n' := (Order.shift_le hN).wk.wk
      have ltT : Δ ⊢[PRAAx] lt t (Syn.shift N) := Prf.hyp0
      have ltN := lt_of_lt_of_le ltT bound
      have widthEq := smith_elimination_width (Γ := Δ) P' C' p' cap A' n' U' t
      have positive : Δ ⊢[PRAAx] le one w :=
        le_congr (.eqRefl one) (widthEq.eqTrans (Common.monus_succ_of_lt ltN)).eqSymm
          (Order.succ_le_succ (zero_le (monus n' (succ t))))
      have expand := Common.pos_of_one_le positive
      have prime' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk.wk
      have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2] using (Order.shift_lt found).wk.wk
      have Dpos : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have primePos := le_trans le_one_two (prime_of_test prime').andE₁
      have fields := raw_packet_tensor_unit_fields (Γ := Δ) q' D' C' S'
      have dPos : Δ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm Dpos
      have input' : Δ ⊢[PRAAx] smithCanonicalBit Q d A' n' ≐ one := by
        simpa only [Q, d, P', C', q', p', D', S', H', cap, P, C, q, A', n', Syn.shift, Fm.shift,
          Fm.subst_eq, subst_smithCanonicalBit, width, modulus, subst_sndT, subst_fstT, subst_rawPacketFromTensor,
          subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using input.shift.wk.wk
      have canon := smith_elimination_canonical P' C' p' cap A' n' U' t primePos dPos fields.andE₁ (le_of_lt ltN) input'
      have exMin : Δ ⊢[PRAAx] stateMinimum P' p' cap state ≐ smithMatrixMinimum p' cap d Aq (succ m) := by
        unfold stateMinimum
        ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl p', .eqRefl cap, .eqRefl d, .eqRefl Aq, expand]
      have exCanon : Δ ⊢[PRAAx] stateCanonicalBit P' state ≐ smithCanonicalBit Q d Aq (succ m) := by
        unfold stateCanonicalBit
        ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl Q, .eqRefl d, .eqRefl Aq, expand]
      have reduced := (smith_canonical_bit_reflect Q d Aq (succ m)).iffMp (exCanon.eqSymm.eqTrans canon)
      have oldWidth : Δ ⊢[PRAAx] smithStateDeterminant P' C' U' state ≐
          productVector Q T d V (residueDeterminant Q T d U' Aq (succ m)) := by
        unfold smithStateDeterminant
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
          (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
          with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl V, .eqRefl U', .eqRefl Aq, expand]
      have available : Δ ⊢[PRAAx] smithLivePrefix P' C' p' cap A' n' U' (Syn.shift N) ⋎
          smithDeterminantPaid P' C' p' H' (Syn.shift initial) W' := by
        simpa only [P', C', q', p', D', S', H', W', cap, P, C, q, A', n', U', initial, Syn.shift, Fm.shift,
          Fm.subst_or, subst_smithLivePrefix, subst_smithDeterminantPaid, subst_smithStateDeterminant, smithState,
          pairVector, subst_pairT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
          pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using canContinue.shift.wk.wk
      have strict : Δ ⊢[PRAAx] lt (smithMatrixMinimum p' cap d Aq (succ m)) cap := by
        refine .orE available ?_ ?_
        · have raw := smith_live_prefix_at P' C' p' cap A' n' U' (Syn.shift N) t Prf.hyp0 ltT.wk
          exact lt_congr exMin.wk (.eqRefl cap) raw
        · have eq := oldWidth.eqSymm.eqTrans (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
          have paid := paid_determinant_congr P' C' p' H' W' eq.wk Prf.hyp0
          exact monic_paid_smith_pivot_strict p' D' S' H' Aq (succ m) U' V W' prime'.wk Dpos.wk
            (Order.succ_le_succ (zero_le m)) reduced.wk paid
      have advance := monic_smith_advance_preserves_determinant p' D' S' U' Aq m H' e V prime' Dpos found'
        strict reduced
      have step := state_determinant_congr P' C' U' (smith_elimination_succ (Γ := Δ) P' C' p' cap A' n' U' t)
      have goal := step.eqTrans (advance.eqSymm.eqTrans (oldWidth.eqSymm.eqTrans (Prf.hyp0.wk : Δ ⊢[PRAAx] I)))
      simpa only [Δ, I, state, P', C', q', p', D', S', H', cap, P, C, q, A', n', U', t, Fm.subst_eq,
        subst_smithStateDeterminant, subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord,
        subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using goal
  simpa only [I, state, initial, P', C', p', D', S', A', n', U', H', cap, q', P, C, q, t, Fm.subst_eq,
    subst_smithStateDeterminant, subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord,
    subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using result

/-- The actual bounded recurrence preserves the original packed
determinant product over its live prefix. -/
theorem monic_smith_elimination_determinant (p D S A n U H N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithLivePrefix P C p (succ H) A n U N) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input livePrefix
  exact monic_smith_elimination_determinant_core p D S A n U H zero N hpc hD found hN input (.orI₁ livePrefix)

/-- The original paid determinant budget supplies every strict pivot
needed by the actual bounded elimination. -/
theorem monic_smith_paid_elimination_determinant (p D S A n U H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] smithStateDeterminant P C U (smithElimination P C p (succ H) A n U N) ≐
      smithStateDeterminant P C U (smithState A n zero U)) := by
  intro q C P input paid
  exact monic_smith_elimination_determinant_core p D S A n U H W N hpc hD found hN input (.orI₂ paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationDeterminant
