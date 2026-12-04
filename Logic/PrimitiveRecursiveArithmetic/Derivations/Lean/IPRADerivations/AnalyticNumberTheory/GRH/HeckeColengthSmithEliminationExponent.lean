import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithResidueFactorBit

/-! The actual computed Smith exponent sum is bounded by the original
paid determinant at every bounded stage. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationExponent

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithState subst_smithState
  smithStateField subst_smithStateField smith_state_field_at smith_elimination_zero smith_elimination_succ)
open HeckeColengthSmithEliminationCanonical (stateCanonicalBit smith_elimination_canonical)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant subst_smithStateDeterminant
  smithDeterminantPaid subst_smithDeterminantPaid monic_smith_paid_elimination_determinant)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithExponentStep (monic_smith_paid_advance_exponent)
open HeckeColengthSmithExponentWord (smithExponentPrefixSum smith_emitted_sum_eq_register)
open HeckeColengthSmithResidueFactorBit (residueFactorBit subst_residueFactorBit residue_factor_bit_reflect)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def stateExponentBound (P p H state : PTm k) : Fm PTm k :=
  let e := smithStateField state 2
  let V := smithStateField state 3
  le e H ⋏ residueFactorBit (modulus P) (width P) (pw p e) V ≐ one

ipra_subst stateExponentBound [subst_le, subst_smithStateField, subst_residueFactorBit,
  modulus, width, subst_fstT, subst_sndT, pw, subst_ap2]

private theorem state_field_congr {X Y : PTm k} (i : Fin 4) (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateField X i ≐ smithStateField Y i := by
  ipra_congr (smithStateField (var 0) i : PTm 1) with [eq] using [subst_smithStateField]

private theorem state_exponent_bound_congr (P p H : PTm k) {X Y : PTm k}
    (eq : Γ ⊢[PRAAx] X ≐ Y) (h : Γ ⊢[PRAAx] stateExponentBound P p H Y) :
    Γ ⊢[PRAAx] stateExponentBound P p H X := by
  let Q := modulus P
  let d := width P
  have e := state_field_congr 2 eq
  have V := state_field_congr 3 eq
  have test : Γ ⊢[PRAAx] residueFactorBit Q d (pw p (smithStateField X 2)) (smithStateField X 3) ≐
      residueFactorBit Q d (pw p (smithStateField Y 2)) (smithStateField Y 3) := by
    ipra_congr (residueFactorBit (var 0) (var 1) (pw (var 2) (var 3)) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl d, .eqRefl p, e, V]
  exact .andI (le_congr e.eqSymm (.eqRefl H) h.andE₁) (test.eqTrans h.andE₂)

private theorem initial_exponent_bound (P p H A n U : PTm k)
    (reduced : Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one U) :
    Γ ⊢[PRAAx] stateExponentBound P p H (smithState A n zero U) := by
  let Q := modulus P
  let d := width P
  let init := smithState A n zero U
  have eEq : Γ ⊢[PRAAx] smithStateField init 2 ≐ zero := smith_state_field_at A n zero U 2
  have vEq : Γ ⊢[PRAAx] smithStateField init 3 ≐ U := smith_state_field_at A n zero U 3
  have powerEq := (congrAp2 powF eEq (.eqRefl p)).eqTrans (pw_zero p)
  have test : Γ ⊢[PRAAx] residueFactorBit Q d (pw p (smithStateField init 2)) (smithStateField init 3) ≐
      residueFactorBit Q d one U := by
    ipra_congr (residueFactorBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl d, powerEq, vEq]
  exact .andI (le_congr eEq.eqSymm (.eqRefl H) (zero_le H))
    (test.eqTrans ((residue_factor_bit_reflect Q d one U).iffMpr reduced))

private theorem unit_vector_canonical (P : PTm k) (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one (unitVector P) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let q := modulus P'
  let d := width P'
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift (width P)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l d := by
    simpa only [Δ, P', d, width, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (width P)))
  have pQ : Δ ⊢[PRAAx] le one q := by
    simpa only [P', q, modulus, Syn.shift, subst_fstT] using (Order.shift_one_le positive).wk
  have read := residue_word_vector_at q d (HeckeColengthPackedMinor.unitWord P') l live
  have reduced := lt_congr read.eqSymm (.eqRefl q) (rem_lt _ _ pQ)
  have factor : Δ ⊢[PRAAx] rem (entry (unitVector P') l) one ≐ zero := rem_one _
  simpa only [Δ, P', q, d, l, Syn.shift, modulus, width, unitVector, HeckeColengthPackedMinor.unitWord, residueWordVector,
    subst_fstT, subst_sndT, subst_digitRows, subst_entry, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using Prf.andI reduced factor

/-- The exact bounded program's exponent register is at most the
original paid budget, and its pivot product has that exact common factor. -/
theorem monic_smith_paid_elimination_exponent (p D S A n H W N : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hN : Γ ⊢[PRAAx] le N n) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let U := unitVector P
    let state := smithElimination P C p (succ H) A n U N
    let e := smithStateField state 2
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] le e H ⋏ divisibleResidueRow Q d (pw p e) (smithStateField state 3)) := by
  intro q C P Q d U state e input paid
  let p' := Syn.shift p
  let D' := Syn.shift D
  let S' := Syn.shift S
  let A' := Syn.shift A
  let n' := Syn.shift n
  let H' := Syn.shift H
  let W' := Syn.shift W
  let cap := succ H'
  let q' := pw p' cap
  let C' := monicProductWord q' D' (prescribedMonicWord p' cap D')
  let P' := rawPacketFromTensor q' D' C' S'
  let U' := unitVector P'
  let t : PTm (k+1) := var 0
  let run := smithElimination P' C' p' cap A' n' U' t
  let initial := smithStateDeterminant P C U (smithState A n zero U)
  let I : Fm PTm (k+1) := stateExponentBound P' p' H' run
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, trivial⟩) ?_ ?_
    · have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
      have hp := le_trans le_one_two (prime_of_test hpc).andE₁
      have positive := le_congr (.eqRefl one) fields.andE₁.eqSymm (pw_one_le hp (succ H))
      have ini := state_exponent_bound_congr P p H (smith_elimination_zero (Γ := Γ) P C p (succ H) A n U)
        (initial_exponent_bound P p H A n U (unit_vector_canonical P positive))
      simpa only [I, run, P', C', p', D', S', A', n', U', H', cap, q', P, C, q, U, t, subst_stateExponentBound,
        subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        unitVector, HeckeColengthPackedMinor.unitWord, residueWordVector, modulus, width, subst_fstT, subst_sndT,
        subst_digitRows, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using ini
    · refine .impI ?_
      let Δ := lt t (Syn.shift N) :: I :: Γ.map Fm.shift
      let Aq := smithStateField run 0
      let w := smithStateField run 1
      let m := pred w
      let c := smithStateField run 2
      let V := smithStateField run 3
      let Q' := modulus P'
      let d' := width P'
      let T' := productTable P' C'
      have bound : Δ ⊢[PRAAx] le (Syn.shift N) n' := (Order.shift_le hN).wk.wk
      have ltN := lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt t (Syn.shift N)) bound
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
      have dPos : Δ ⊢[PRAAx] le one d' := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm Dpos
      have input' : Δ ⊢[PRAAx] smithCanonicalBit Q' d' A' n' ≐ one := by
        simpa only [Q', d', P', C', q', p', D', S', H', cap, P, C, q, Q, d, A', n', Syn.shift, Fm.shift,
          Fm.subst_eq, subst_smithCanonicalBit, width, modulus, subst_sndT, subst_fstT, subst_rawPacketFromTensor,
          subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using input.shift.wk.wk
      have canonical := smith_elimination_canonical P' C' p' cap A' n' U' t primePos dPos fields.andE₁ (le_of_lt ltN) input'
      have exCanon : Δ ⊢[PRAAx] stateCanonicalBit P' run ≐ smithCanonicalBit Q' d' Aq (succ m) := by
        unfold stateCanonicalBit
        ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl Q', .eqRefl d', .eqRefl Aq, expand]
      have reduced := (smith_canonical_bit_reflect Q' d' Aq (succ m)).iffMp (exCanon.eqSymm.eqTrans canonical)
      have earlier := (residue_factor_bit_reflect Q' d' (pw p' c) V).iffMp (Prf.hyp0.wk : Δ ⊢[PRAAx] I).andE₂
      have originalPaid : Δ ⊢[PRAAx] (smithDeterminantPaid P C p H initial W).shift := paid.shift.wk.wk
      have paid' : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H'
          (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
        simpa only [P', C', q', p', D', S', H', W', cap, P, C, q, A', n', U', U, initial, Syn.shift, Fm.shift,
          subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState,
          unitVector, HeckeColengthPackedMinor.unitWord, residueWordVector, modulus, width, subst_digitRows,
          subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
          pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using originalPaid
      have invariant := monic_smith_paid_elimination_determinant p' D' S' A' n' U' H' W' t prime' Dpos found'
        (le_of_lt ltN) input' paid'
      let current := productVector Q' T' d' V (residueDeterminant Q' T' d' U' Aq (succ m))
      have oldToCurrent : Δ ⊢[PRAAx] smithStateDeterminant P' C' U' run ≐ current := by
        unfold smithStateDeterminant current
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
          (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
          with [.eqRefl Q', .eqRefl T', .eqRefl d', .eqRefl V, .eqRefl U', .eqRefl Aq, expand]
      have payCurrent : Δ ⊢[PRAAx] smithDeterminantPaid P' C' p' H' current W' := by
        have eq := oldToCurrent.eqSymm.eqTrans invariant
        have payCongr : Δ ⊢[PRAAx] productVector Q' T' d' current W' ≐
            productVector Q' T' d' (smithStateDeterminant P' C' U' (smithState A' n' zero U')) W' := by
          ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
            with [.eqRefl Q', .eqRefl T', .eqRefl d', eq, .eqRefl W']
        exact payCongr.eqTrans paid'
      have step := monic_smith_paid_advance_exponent p' D' S' U' Aq m H' c V W' prime' Dpos found' reduced earlier payCurrent
      let next := HeckeColengthSmithElimination.smithAdvance P' C' p' cap Aq m c V
      have nextBit := (residue_factor_bit_reflect Q' d' (pw p' (smithStateField next 2)) (smithStateField next 3)).iffMpr step.andE₂
      have new : Δ ⊢[PRAAx] stateExponentBound P' p' H' next := .andI step.andE₁ nextBit
      have goal := state_exponent_bound_congr P' p' H' (smith_elimination_succ (Γ := Δ) P' C' p' cap A' n' U' t) new
      simpa only [Δ, I, run, P', C', q', p', D', S', H', cap, P, C, q, A', n', U', t, subst_stateExponentBound,
        subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
        unitVector, HeckeColengthPackedMinor.unitWord, residueWordVector, modulus, width, subst_fstT, subst_sndT,
        subst_digitRows, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using goal
  have finalFact : Γ ⊢[PRAAx] stateExponentBound P p H state := by
    simpa only [I, run, state, P', C', p', D', S', A', n', U', H', cap, q', P, C, q, U, t, subst_stateExponentBound,
      subst_smithElimination, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      unitVector, HeckeColengthPackedMinor.unitWord, residueWordVector, modulus, width, subst_fstT, subst_sndT,
      subst_digitRows, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  exact .andI finalFact.andE₁ ((residue_factor_bit_reflect Q d (pw p e) (smithStateField state 3)).iffMp finalFact.andE₂)

/-- The sum of the emitted Smith exponents through all original
matrix rows is at most the original determinant's paid budget. -/
theorem monic_smith_paid_exponent_word_sum (p D S A n H W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    (Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] le (smithExponentPrefixSum P C p (succ H) A n U n) H) := by
  intro q C P U reduced paid
  have bound := (monic_smith_paid_elimination_exponent p D S A n H W n hpc hD found (le_refl n) reduced paid).andE₁
  exact le_congr (smith_emitted_sum_eq_register P C p (succ H) A n U n (le_refl n)) (.eqRefl H) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationExponent
