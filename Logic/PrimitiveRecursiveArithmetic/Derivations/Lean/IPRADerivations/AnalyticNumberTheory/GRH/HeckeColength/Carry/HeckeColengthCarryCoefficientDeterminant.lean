import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The original carrying coefficients scale the determinant on any target operand. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryCoefficientAction (monic_fixed_carry_matrix_action_at)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix subst_carryColumn
  monic_fixed_carry_prefix_preserves_determinant)
open HeckeColengthCarryScale (scaleResidueRow subst_scaleResidueRow monic_scaled_residue_row_determinant_at)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width subst_augmentedCell)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_hyp matrix_entry_row_bound
  matrix_entry_column_bound matrix_entry_digit_bound equal_residue_matrices_intro)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem fixed_carry_product_residues (q D F S A X a n c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let B := fixedCarryShearPrefix P C X M n p n
    let G := scaleResidueRow P C B (scaledUnit P a) n p
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) n (residueMatrixProduct P C M X n) G) := by
  intro C P p M B G hp
  refine equal_residue_matrices_intro (modulus P) (width P) n _ _ ?_
  let Δ := matrixEntryContext (width P) n Γ
  let q' := shiftThree q
  let D' := shiftThree D
  let F' := shiftThree F
  let S' := shiftThree S
  let A' := shiftThree A
  let X' := shiftThree X
  let a' := shiftThree a
  let n' := shiftThree n
  let c' := shiftThree c
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let p' := choosePivot P' C' (sourceColumn A' n' c') n'
  let M' := carryColumn P' C' A' a' n' c'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [Δ, q', shiftThree, Fm.shift, Syn.shift, subst_le, two, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) n hq
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa only [Δ, D', shiftThree, Fm.shift, Syn.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using matrix_entry_hyp (width P) n hD
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, F', q', D', shiftThree, Fm.shift, Syn.shift, subst_lt, pw, subst_ap2] using matrix_entry_hyp (width P) n hF
  have hp' : Δ ⊢[PRAAx] lt p' n' := by
    simpa only [Δ, q', D', F', S', A', n', c', P', C', p', P, C, p, shiftThree, Fm.shift, Syn.shift,
      subst_lt, subst_rawPacketFromTensor, subst_monicProductWord, subst_choosePivot, subst_sourceColumn] using
      matrix_entry_hyp (width P) n hp
  have hi := matrix_entry_row_bound (Γ := Γ) (width P) n
  have hj := matrix_entry_column_bound (Γ := Γ) (width P) n
  have hl : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, q', D', F', S', P', C', P, C, shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using matrix_entry_digit_bound (Γ := Γ) (width P) n
  have actual := residue_matrix_product_at P' C' M' X' n' (var 2) (var 1) (var 0) hi hj hl
  have scale := monic_fixed_carry_matrix_action_at q' D' F' S' A' X' a' n' c' (var 2) (var 1) (var 0)
    hq' hD' hF' hi hj hp' hl
  simpa only [Δ, q', D', F', S', A', X', a', n', c', P', C', p', M', P, C, p, M, B, G, shiftThree, Syn.shift,
    modulus, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_choosePivot, subst_sourceColumn,
    subst_carryColumn, subst_residueMatrixProduct, subst_fixedCarryShearPrefix, subst_scaleResidueRow,
    scaledUnit, subst_augmentedCell, ConciseIPRA.PTm.subst_zero, rem] using congrAp2 remF (actual.eqTrans scale.eqSymm) (.eqRefl (modulus P'))

/-- Left multiplication by the actual original coefficient matrix scales
the determinant of an independent target by the prescribed scalar. -/
theorem monic_carry_coefficient_mul_det_at (q D F S U A X a n c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let det Z := residueDeterminant (modulus P) (productTable P C) (width P) U Z n
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det (residueMatrixProduct P C M X n)) l ≐
      rem (a * entry (det X) l) (modulus P)) := by
  intro C P p M det hp hl
  let Q := modulus P
  let B := fixedCarryShearPrefix P C X M n p n
  let G := scaleResidueRow P C B (scaledUnit P a) n p
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have same := fixed_carry_product_residues q D F S A X a n c hq hD hF hp
  have action := residue_determinant_matrix_congr_at Q (productTable P C) (width P) U
    (residueMatrixProduct P C M X n) G n l pos hl same
  have scale := monic_scaled_residue_row_determinant_at q D F S U B a n p l hq hD hF hp hl
  have shear := monic_fixed_carry_prefix_preserves_determinant q D F S U X M n p n l hq hD hF (le_refl n) hp hl
  exact action.eqTrans (scale.eqTrans (congrAp2 remF (congrMul (.eqRefl a) shear) (.eqRefl Q)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientDeterminant
