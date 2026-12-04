import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceAlignment

/-! The exact original projection starts at the computed identity basis,
original matrix, and identity column addresses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceInitial

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueMatrixRelation (matrixEntryContext shiftThree matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound matrix_entry_hyp)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smith_basis_prefix_zero)
open HeckeColengthSmithElimination (smithElimination subst_smithElimination smithStateField subst_smithStateField
  smithState smith_state_field_at smith_elimination_zero)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithSourceAlignment (activeColumnsAgree active_columns_agree_intro)
open HeckeColengthSmithSourceColumns (smithColumnPrefix subst_smithColumnPrefix smith_column_prefix_zero_at)

set_option autoImplicit false
set_option maxHeartbeats 840000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- At the initial stage, every active coordinate equals the corresponding
original coordinate projected along the actual computed initial basis. -/
theorem monic_smith_source_alignment_zero (q D F S p H A n U : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let state := smithElimination P C p H A n U zero
    let w := smithStateField state 1
    let B := smithBasisPrefix P C p H A n U zero
    let cols := smithColumnPrefix P C p H A n U zero
    let proj := residueMatrixProductRect P C B A n n
    Γ ⊢[PRAAx] activeColumnsAgree (modulus P) (width P) (smithStateField state 0) proj cols w := by
  intro C P state w B cols proj
  let Q := modulus P
  let d := width P
  refine active_columns_agree_intro Q d (smithStateField state 0) proj cols w ?_
  let Δ := matrixEntryContext d w Γ
  let q' := shiftThree q
  let D' := shiftThree D
  let F' := shiftThree F
  let S' := shiftThree S
  let p' := shiftThree p
  let H' := shiftThree H
  let A' := shiftThree A
  let n' := shiftThree n
  let U' := shiftThree U
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let d' := width P'
  let Q' := modulus P'
  let state' := smithElimination P' C' p' H' A' n' U' zero
  let w' := smithStateField state' 1
  let B' := smithBasisPrefix P' C' p' H' A' n' U' zero
  let cols' := smithColumnPrefix P' C' p' H' A' n' U' zero
  let proj' := residueMatrixProductRect P' C' B' A' n' n'
  let i : PTm (k+3) := var 1
  let j : PTm (k+3) := var 2
  let l : PTm (k+3) := var 0
  have hw : Δ ⊢[PRAAx] w' ≐ n' :=
    (smith_elimination_width P' C' p' H' A' n' U' zero).eqTrans (monus_zero n')
  have hi : Δ ⊢[PRAAx] lt i n' := by
    refine lt_congr (.eqRefl i) hw ?_
    simpa only [Δ, i, d, w, state, P, C, w', state', P', C', p', H', A', n', U', d', q', D', F', S',
      shiftThree, Syn.shift, subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor,
      subst_monicProductWord, ConciseIPRA.PTm.subst_zero] using matrix_entry_column_bound (Γ := Γ) d w
  have hj : Δ ⊢[PRAAx] lt j n' := by
    refine lt_congr (.eqRefl j) hw ?_
    simpa only [Δ, j, d, w, state, P, C, w', state', P', C', p', H', A', n', U', d', q', D', F', S',
      shiftThree, Syn.shift, subst_smithStateField, subst_smithElimination, subst_rawPacketFromTensor,
      subst_monicProductWord, ConciseIPRA.PTm.subst_zero] using matrix_entry_row_bound (Γ := Γ) d w
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P, C, P', C', q', D', F', S', shiftThree, Syn.shift, width,
      subst_sndT, subst_fstT, subst_rawPacketFromTensor, subst_monicProductWord] using matrix_entry_digit_bound (Γ := Γ) d w
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', shiftThree, Syn.shift, Fm.shift, subst_le, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp d w hq
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftThree, Syn.shift, Fm.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp d w hD
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using matrix_entry_hyp d w hF
  have zeroState := smith_elimination_zero (Γ := Δ) P' C' p' H' A' n' U'
  have matrix : Δ ⊢[PRAAx] smithStateField state' 0 ≐ A' := by
    refine (?_ : Δ ⊢[PRAAx] smithStateField state' 0 ≐ smithStateField (smithState A' n' zero U') 0).eqTrans
      (smith_state_field_at A' n' zero U' 0)
    ipra_congr (smithStateField (var 0) 0 : PTm 1) with [zeroState] using [subst_smithStateField]
  have address := smith_column_prefix_zero_at P' C' p' H' A' n' U' j hj
  have zeroBasis := smith_basis_prefix_zero (Γ := Δ) P' C' p' H' A' n' U'
  have existing : Δ ⊢[PRAAx] entry (cell (residueMatrixProductRect P' C' (residueIdentity P' n') A' n' n') i j) l ≐
      rem (entry (cell A' i j) l) Q' := monic_residue_identity_left_at q' D' F' S' A' n' i j l hq' hD' hF' hi hj hl
  have fixed : Δ ⊢[PRAAx] rem (entry (cell proj' i (entry cols' j)) l) Q' ≐
      rem (entry (cell A' i j) l) Q' := by
    unfold proj'
    refine (congrAp2 remF (Prf.eqTrans ?_ existing) (.eqRefl Q')).eqTrans
      (rem_rem' _ (Common.pos_of_one_le (raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq'))))
    ipra_congr (entry (cell (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 4))
      (var 5) (var 6)) (var 7) : PTm 8)
      with [.eqRefl P', .eqRefl C', zeroBasis, .eqRefl A', .eqRefl n', .eqRefl i, address, .eqRefl l]
  have result := (congrAp2 remF (entry_congr (entry_congr (entry_congr matrix (.eqRefl i)) (.eqRefl j)) (.eqRefl l))
    (.eqRefl Q')).eqTrans fixed.eqSymm
  simpa only [Δ, i, j, l, Q, P, C, proj, B, cols, state, proj', B', cols', state', Q', C', P',
    q', D', F', S', p', H', A', n', U', shiftThree, Syn.shift, modulus, subst_fstT, subst_cell, subst_entry, rem, cell,
    subst_residueMatrixProductRect, subst_smithBasisPrefix, subst_smithColumnPrefix, subst_smithElimination,
    subst_smithStateField, subst_rawPacketFromTensor, subst_monicProductWord, ConciseIPRA.PTm.subst_zero] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSourceInitial
