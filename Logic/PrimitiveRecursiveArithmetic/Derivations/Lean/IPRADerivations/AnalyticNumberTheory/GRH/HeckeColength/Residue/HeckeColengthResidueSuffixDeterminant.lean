import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFirstPivotProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-! The determinant of a trailing square with a cleared first column is
its original addressed diagonal factor times the next trailing determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixDeterminant

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueFirstPivotProduct (monic_residue_first_pivot_product_at)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot subst_clearedOutsidePivot)
open HeckeColengthResidueSuffix
  (residueSquareSuffix subst_residueSquareSuffix residue_square_suffix_at residue_square_suffix_deleted)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 840000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem suffix_diagonal_cell (A o m : PTm k) :
    Γ ⊢[PRAAx] cell (residueSquareSuffix A o (succ m)) zero zero ≐ cell A o o := by
  have live : Γ ⊢[PRAAx] lt zero (succ m) := Order.lt_succ_of_le (zero_le m)
  have read := residue_square_suffix_at A o (succ m) zero zero live live
  exact read.eqTrans (entry_congr (entry_congr (.eqRefl A) (add_zero o)) (add_zero o))

/-- The packed determinants of adjacent trailing squares satisfy the
literal original diagonal recurrence, with no change of coordinates. -/
theorem monic_residue_suffix_determinant_step (q D F S U A o m : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let B := residueSquareSuffix A o (succ m)
    let R := residueSquareSuffix A (succ o) m
    (Γ ⊢[PRAAx] clearedOutsidePivot B m zero zero d) →
    (Γ ⊢[PRAAx] residueDeterminant Q T d U B (succ m) ≐
      productVector Q T d (cell A o o) (residueDeterminant Q T d U R m)) := by
  intro C P Q d T B R cleared
  let head := cell A o o
  let tail := orderedResidueMinor B m zero zero
  let V := residueDeterminant Q T d U tail m
  let W := residueDeterminant Q T d U R m
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have combined : Γ ⊢[PRAAx] residueDeterminant Q T d U B (succ m) ≐ productVector Q T d (cell B zero zero) V := by
    refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
    let q' := Syn.shift q
    let D' := Syn.shift D
    let F' := Syn.shift F
    let S' := Syn.shift S
    let m' := Syn.shift m
    let B' := Syn.shift B
    let U' := Syn.shift U
    let C' := monicProductWord q' D' F'
    let P' := rawPacketFromTensor q' D' C' S'
    let d' := width P'
    let l : PTm (k+1) := var 0
    let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
    have cap : Δ ⊢[PRAAx] le two q' := by
      simpa only [q', Fm.shift, Syn.shift, subst_le, two,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_le hq).wk
    have degree : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
    have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
      simpa only [F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
    have hl : Δ ⊢[PRAAx] lt l d' := by
      simpa only [Δ, l, d, d', P, C, P', C', q', D', F', S', Syn.shift, width, subst_fstT, subst_sndT,
        subst_rawPacketFromTensor, subst_monicProductWord] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
    have clear : Δ ⊢[PRAAx] clearedOutsidePivot B' m' zero zero d' := by
      simpa only [B', m', d', d, P, C, P', C', q', D', F', S', Fm.shift, Syn.shift, subst_clearedOutsidePivot,
        width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, ConciseIPRA.PTm.subst_zero]
        using cleared.shift.wk
    have step := monic_residue_first_pivot_product_at q' D' F' S' U' B' m' l cap degree fit hl clear
    simpa only [Δ, l, V, tail, B', q', D', F', S', m', U', C', P', d', Q, T, d, P, C, Syn.shift,
      subst_productVector, subst_residueDeterminant, subst_orderedResidueMinor, subst_cell, subst_entry,
      subst_productTable, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using step
  have tails : Γ ⊢[PRAAx] equalResidues Q d V W := by
    refine .allI (.impI ?_)
    let l : PTm (k+1) := var 0
    let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
    let Q' := Syn.shift Q
    let d' := Syn.shift d
    let T' := Syn.shift T
    let U' := Syn.shift U
    let A' := Syn.shift A
    let o' := Syn.shift o
    let m' := Syn.shift m
    have cmp := residue_square_suffix_deleted (Γ := Δ) Q' d' A' o' m'
    have read := residue_determinant_matrix_congr_at Q' T' d' U'
      (orderedResidueMinor (residueSquareSuffix A' o' (succ m')) m' zero zero)
      (residueSquareSuffix A' (succ o') m') m' l (Order.shift_one_le positive).wk Prf.hyp0 cmp
    simpa only [Δ, l, V, W, tail, B, R, Q', d', T', U', A', o', m', Syn.shift,
      subst_residueDeterminant, subst_orderedResidueMinor, subst_residueSquareSuffix,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using congrAp2 remF read (.eqRefl Q')
  have hcell := suffix_diagonal_cell (Γ := Γ) A o m
  have heads : Γ ⊢[PRAAx] equalResidues Q d (cell B zero zero) head := by
    refine .allI (.impI ?_)
    simpa only [B, head, Syn.shift, subst_cell, subst_entry, ConciseIPRA.PTm.subst_zero] using
      congrAp2 remF (entry_congr hcell.shift.wk (.eqRefl (var 0))) (.eqRefl (subst (fun i => var i.succ) Q))
  exact combined.eqTrans (product_vector_congr_residues Q T d (cell B zero zero) V head W positive heads tails)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixDeterminant
