import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBasisInsertion
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithEmittedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Inserting the selector for an emitted pivot row before multiplying
by the emitted basis reconstructs that row in its old active location. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackfillProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion (compressed inverse_before_skip)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity monic_residue_identity_left_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBasisInsertion (insertBasisRow subst_insertBasisRow insert_basis_row_pivot insert_basis_row_other)
open HeckeColengthSmithBasisPrefix (deleteBasisRow subst_deleteBasisRow delete_basis_row_at)
open HeckeColengthSmithColumnAction (smithColumnAgreement subst_smithColumnAgreement smith_column_agreement_at)
open HeckeColengthSmithEmittedProjection (residue_matrix_product_rect_agrees_at_row)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_row_bound
  zero_column_digit_bound zero_column_hyp)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Inserting the emitted row's selector reconstructs the previously
transformed basis at every ambient projection coordinate. Previous
backward coefficients read the already retained smaller basis. -/
theorem monic_smith_backfill_product_at (q D F S E K V retained m m₀ n t r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le (succ m) n) (bound : Γ ⊢[PRAAx] le m m₀)
    (ht : Γ ⊢[PRAAx] lt t n) (hr : Γ ⊢[PRAAx] lt r (succ m)) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j n) (pivot : Γ ⊢[PRAAx] entry E t ≐ entry V r)
    (retainedRead : Γ ⊢[PRAAx] retained ≐ deleteBasisRow V m n r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let old := residueMatrixProductRect P C K E n n
    let R := insertBasisRow K (entry (residueIdentity P n) t) m r
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d old retained m₀ j j) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C R E n n) i j) l ≐ rem (entry (cell V i j) l) Q) := by
  intro C P Q d old R hl previous
  let I := residueIdentity P n
  let tRow := entry I t
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have inAmbient := lt_of_lt_of_le hi capacity
  refine .orE (eq_or_ne i r) ?_ ?_
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have row : Δ ⊢[PRAAx] entry R i ≐ entry I t :=
      (entry_congr (.eqRefl R) same).eqTrans (insert_basis_row_pivot K tRow m r hr).wk
    have transfer := residue_matrix_product_rect_agrees_at_row P C R I E n n i t j l
      positive.wk inAmbient.wk ht.wk hj.wk hl.wk row
    have read : Δ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C I E n n) t j) l ≐ rem (entry (cell E t j) l) Q :=
      (monic_residue_identity_left_at q D F S E n t j l hq hD hF ht hj hl).wk
    have eq := (entry_congr (entry_congr pivot.wk (.eqRefl j)) (.eqRefl l)).eqTrans
      (entry_congr (entry_congr (entry_congr (.eqRefl V) same.eqSymm) (.eqRefl j)) (.eqRefl l))
    exact transfer.eqTrans (read.eqTrans (congrAp2 remF eq (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    let s := compressed r i
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have ins := insert_basis_row_other K tRow m r i hi.wk off
    have back := inverse_before_skip m r i hr.wk hi.wk off
    have hs : Δ ⊢[PRAAx] lt s n :=
      lt_of_lt_of_le back.andE₁ (le_trans (le_succ_self m) capacity.wk)
    have transfer := residue_matrix_product_rect_agrees_at_row P C R K E n n i s j l
      positive.wk inAmbient.wk hs hj.wk hl.wk ins
    have remOld := residue_matrix_product_rect_at P C K E n n s j l hs hj.wk hl.wk
    have clean : Δ ⊢[PRAAx] entry (cell old s j) l ≐ rem (entry (cell old s j) l) Q :=
      remOld.eqTrans ((rem_rem' _ (Common.pos_of_one_le positive.wk)).eqSymm.eqTrans
        (congrAp2 remF remOld.eqSymm (.eqRefl Q)))
    have residue := smith_column_agreement_at Q d old retained m₀ j j s previous.wk (lt_of_lt_of_le back.andE₁ bound.wk)
    have cmp : Δ ⊢[PRAAx] rem (entry (cell old s j) l) Q ≐ rem (entry (cell retained s j) l) Q := by
      have rule : Δ ⊢[PRAAx] lt l d ⟶ rem (entry (cell old s j) l) Q ≐ rem (entry (cell retained s j) l) Q := by
        ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2] using residue.allE l
      exact rule.impE hl.wk
    have chosen := (entry_congr (entry_congr retainedRead.wk (.eqRefl s)) (.eqRefl j)).eqTrans
      ((delete_basis_row_at V m n r s j back.andE₁ hj.wk).eqTrans
        (entry_congr (entry_congr (.eqRefl V) back.andE₂) (.eqRefl j)))
    exact transfer.eqTrans (clean.eqTrans (cmp.eqTrans (congrAp2 remF (entry_congr chosen (.eqRefl l)) (.eqRefl Q))))

/-- The restored forward-basis column is the correct right operand
for the next inverse multiplication. -/
theorem monic_smith_backfill_product_column (q D F S E K V retained m m₀ n t r j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le (succ m) n) (bound : Γ ⊢[PRAAx] le m m₀)
    (ht : Γ ⊢[PRAAx] lt t n) (hr : Γ ⊢[PRAAx] lt r (succ m)) (hj : Γ ⊢[PRAAx] lt j n)
    (pivot : Γ ⊢[PRAAx] entry E t ≐ entry V r)
    (retainedRead : Γ ⊢[PRAAx] retained ≐ deleteBasisRow V m n r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let old := residueMatrixProductRect P C K E n n
    let R := insertBasisRow K (entry (residueIdentity P n) t) m r
    (Γ ⊢[PRAAx] smithColumnAgreement Q d old retained m₀ j j) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d (residueMatrixProductRect P C R E n n) V (succ m) j j) := by
  intro C P Q d old R previous
  refine .allI (.impI (.allI (.impI ?_)))
  let w := succ m
  let Δ := zeroColumnContext d w Γ
  let q' := shiftTwo q
  let D' := shiftTwo D
  let F' := shiftTwo F
  let S' := shiftTwo S
  let E' := shiftTwo E
  let K' := shiftTwo K
  let V' := shiftTwo V
  let retained' := shiftTwo retained
  let m' := shiftTwo m
  let m₀' := shiftTwo m₀
  let n' := shiftTwo n
  let t' := shiftTwo t
  let r' := shiftTwo r
  let j' := shiftTwo j
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let old' := residueMatrixProductRect P' C' K' E' n' n'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', shiftTwo, Syn.shift, Fm.shift, subst_le, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d w hq
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [D', shiftTwo, Syn.shift, Fm.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using zero_column_hyp d w hD
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', shiftTwo, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using zero_column_hyp d w hF
  have cap' : Δ ⊢[PRAAx] le (succ m') n' := by
    simpa only [m', n', shiftTwo, Syn.shift, Fm.shift, subst_le, ConciseIPRA.PTm.subst_succ] using zero_column_hyp d w capacity
  have bound' : Δ ⊢[PRAAx] le m' m₀' := by
    simpa only [m', m₀', shiftTwo, Syn.shift, Fm.shift, subst_le] using zero_column_hyp d w bound
  have ht' : Δ ⊢[PRAAx] lt t' n' := by
    simpa only [t', n', shiftTwo, Syn.shift, Fm.shift, subst_lt] using zero_column_hyp d w ht
  have hr' : Δ ⊢[PRAAx] lt r' (succ m') := by
    simpa only [r', m', shiftTwo, Syn.shift, Fm.shift, subst_lt, ConciseIPRA.PTm.subst_succ] using zero_column_hyp d w hr
  have hi' : Δ ⊢[PRAAx] lt i (succ m') := by
    simpa only [Δ, i, w, m', shiftTwo, Syn.shift, ConciseIPRA.PTm.subst_succ] using zero_column_row_bound (Γ := Γ) d w
  have hj' : Δ ⊢[PRAAx] lt j' n' := by
    simpa only [j', n', shiftTwo, Syn.shift, Fm.shift, subst_lt] using zero_column_hyp d w hj
  have hl' : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P, C, P', C', q', D', F', S', shiftTwo, Syn.shift, width, subst_sndT, subst_fstT,
      subst_rawPacketFromTensor, subst_monicProductWord] using zero_column_digit_bound (Γ := Γ) d w
  have pivot' : Δ ⊢[PRAAx] entry E' t' ≐ entry V' r' := by
    simpa only [E', V', t', r', shiftTwo, Syn.shift, Fm.shift, Fm.subst_eq, subst_entry] using zero_column_hyp d w pivot
  have retainedRead' : Δ ⊢[PRAAx] retained' ≐ deleteBasisRow V' m' n' r' := by
    simpa only [retained', V', m', n', r', shiftTwo, Syn.shift, Fm.shift, Fm.subst_eq, subst_deleteBasisRow] using
      zero_column_hyp d w retainedRead
  have previous' : Δ ⊢[PRAAx] smithColumnAgreement Q' d' old' retained' m₀' j' j' := by
    simpa only [Q', d', old', retained', m₀', j', E', K', n', P', C', q', D', F', S', Q, d, P, C, old, shiftTwo, Syn.shift,
      Fm.shift, subst_smithColumnAgreement, subst_residueMatrixProductRect, subst_rawPacketFromTensor,
      subst_monicProductWord, modulus, width, subst_fstT, subst_sndT] using zero_column_hyp d w previous
  have read := monic_smith_backfill_product_at q' D' F' S' E' K' V' retained' m' m₀' n' t' r' i j' l
    hq' hD' hF' cap' bound' ht' hr' hi' hj' pivot' retainedRead' hl' previous'
  have pos := Common.pos_of_one_le (raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq'))
  have result := (congrAp2 remF read (.eqRefl Q')).eqTrans (rem_rem' _ pos)
  simpa only [Δ, i, l, w, Q, d, P, C, R, Q', d', P', C', E', K', V', m', n', t', r', j', q', D', F', S', shiftTwo,
    zeroColumnContext, Syn.shift, subst_cell, subst_entry, subst_residueMatrixProductRect, subst_insertBasisRow, modulus,
    width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_residueIdentity,
    rem, subst_ap2, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Fin.succ_zero_eq_one] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackfillProduct
