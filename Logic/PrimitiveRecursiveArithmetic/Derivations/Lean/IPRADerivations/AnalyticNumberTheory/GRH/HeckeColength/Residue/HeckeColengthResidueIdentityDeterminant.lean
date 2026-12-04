import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminantCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotPermutationProduct

/-! The packed identity has determinant equal to the packet's residue unit. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueIdentityDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant
  (identityRank subst_identityRank identity_rank_word identity_digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix pivot_other_column_at unitVector)
open HeckeColengthPivotPermutationProduct (pivot_determinant_identity_at)
open HeckeColengthPivotUnitReading (unit_product)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold
  product_fold_zero product_fold_succ product_fold_congr_bounded)
open HeckeColengthResidueDeterminant (residueDeterminant factorBody factorData subst_factorData factor_body_at productTerm)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_row_bound matrix_entry_column_bound
  equal_residue_matrices_intro)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitSearch (unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem constant_unit_fold (q T D U m : PTm k)
    (unit : Γ ⊢[PRAAx] productVector q T D U U ≐ U) :
    Γ ⊢[PRAAx] productFold (var 1 : PTm 2) q T D U m U ≐ U := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let i : PTm (k+1) := var 0
  let f : PTm 2 := var 1
  let I := productFold f q' T' D' U' i U' ≐ U'
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst m) := by
    refine qfIndUpTo m trivial ?_ ?_
    · simpa only [I, q', T', D', U', i, Fm.subst_eq, subst_productFold, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using (product_fold_zero (Γ := Γ) f q T D U U)
    · refine .impI ?_
      let Δ := lt i (Syn.shift m) :: I :: Γ.map Fm.shift
      have prior : Δ ⊢[PRAAx] productFold f q' T' D' U' i U' ≐ U' := Prf.hyp0.wk
      have same : Δ ⊢[PRAAx] productVector q' T' D' (productFold f q' T' D' U' i U') U' ≐ productVector q' T' D' U' U' := by
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q', .eqRefl T', .eqRefl D', prior, .eqRefl U']
      have unit' : Δ ⊢[PRAAx] productVector q' T' D' U' U' ≐ U' := by
        simpa only [Δ, q', T', D', U', Fm.shift, Fm.subst_eq, Syn.shift, subst_productVector] using unit.shift.wk.wk
      have unfoldStep : Δ ⊢[PRAAx] productFold f q' T' D' U' (succ i) U' ≐
          productVector q' T' D' (productFold f q' T' D' U' i U') U' := product_fold_succ f q' T' D' U' i U'
      simpa only [I, q', T', D', U', i, Fm.subst_eq, subst_productFold, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift] using unfoldStep.eqTrans (same.eqTrans unit')
  simpa only [I, q', T', D', U', i, Fm.subst_eq, subst_productFold, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using upto

private theorem sentinel_identity (P C m : PTm k) :
    Γ ⊢[PRAAx] equalResidueMatrices (modulus P) (width P) m (residueIdentity P m) (pivotMatrix P C zero zero m m) := by
  refine equal_residue_matrices_intro (modulus P) (width P) m _ _ ?_
  let P' := shiftThree P
  let C' := shiftThree C
  let m' := shiftThree m
  let i : PTm (k+3) := var 2
  let j : PTm (k+3) := var 1
  let l : PTm (k+3) := var 0
  let Δ := matrixEntryContext (width P) m Γ
  have hi := matrix_entry_row_bound (Γ := Γ) (width P) m
  have hj := matrix_entry_column_bound (Γ := Γ) (width P) m
  have other := pivot_other_column_at (Γ := Δ) P' C' zero zero m' m' i j hi hj (Common.ne_of_lt hj)
  have main := (residue_identity_cell_at P' m' i j hi hj).eqTrans other.eqSymm
  simpa only [Δ, P', C', m', i, j, l, shiftThree, Syn.shift, subst_residueIdentity, subst_pivotMatrix,
    modulus, subst_fstT, subst_sndT, rem, ConciseIPRA.PTm.subst_zero] using
      congrAp2 remF (entry_congr main (.eqRefl l)) (.eqRefl (modulus P'))

private theorem sentinel_diagonal_product (P C m : PTm k)
    (unit : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (unitVector P) ≐ unitVector P) :
    Γ ⊢[PRAAx] productTerm (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C zero zero m m) m (identityRank m) ≐ unitVector P := by
  let q := modulus P
  let d := width P
  let T := productTable P C
  let U := unitVector P
  let B := pivotMatrix P C zero zero m m
  let w := wordCode m (identityRank m)
  refine (product_fold_congr_bounded factorBody (var 1 : PTm 2) q T d U m (factorData B m w) U (.allI (.impI ?_))).eqTrans
    (constant_unit_fold q T d U m unit)
  let P' := Syn.shift P
  let C' := Syn.shift C
  let m' := Syn.shift m
  let i : PTm (k+1) := var 0
  let Δ := lt i m' :: Γ.map Fm.shift
  let B' := pivotMatrix P' C' zero zero m' m'
  let w' := wordCode m' (identityRank m')
  have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
  have dig := (digit_congr (.eqRefl m') (identity_rank_word (Γ := Δ) m') (.eqRefl i)).eqTrans (identity_digit m' i hi)
  have atCell : Δ ⊢[PRAAx] cell B' (digit m' w' i) i ≐ cell B' i i :=
    entry_congr (entry_congr (.eqRefl B') dig) (.eqRefl i)
  have val := (factor_body_at (Γ := Δ) B' m' w' i).eqTrans (atCell.eqTrans
    ((pivot_other_column_at P' C' zero zero m' m' i i hi hi (Common.ne_of_lt hi)).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))))
  have result : Δ ⊢[PRAAx] inst2 factorBody i (factorData B' m' w') ≐ inst2 (var 1 : PTm 2) i (unitVector P') := val
  simpa only [Δ, P', C', m', B', w', U, B, w, i, Syn.shift, subst_factorData, subst_identityRank, subst_wordCode,
    subst_pivotMatrix, residueWordVector, subst_digitRows, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using result

/-- The literal identity determinant is the certified unit vector. -/
theorem residue_identity_det_at (P C m l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (residueIdentity P m) m) l ≐ entry (unitVector P) l := by
  have read := residue_determinant_matrix_congr_at (modulus P) (productTable P C) (width P) (unitVector P)
    (residueIdentity P m) (pivotMatrix P C zero zero m m) m l hq hl (sentinel_identity P C m)
  have product := sentinel_diagonal_product P C m (unit_product P C hq cert)
  have digit := residue_word_vector_at (modulus P) (width P) (unitWord P) l hl
  have reduced := (rem_eq_of_eq_rem (Common.pos_of_one_le hq) digit).eqTrans digit.eqSymm
  exact read.eqTrans ((pivot_determinant_identity_at P C zero zero m m l hl).eqTrans
    ((congrAp2 remF (entry_congr product (.eqRefl l)) (.eqRefl (modulus P))).eqTrans reduced))

/-- The generated monic packet supplies the left identity certificate. -/
theorem monic_residue_identity_det_at (q D F S m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (residueIdentity P m) m) l ≐ entry (unitVector P) l) := by
  intro C P hl
  exact residue_identity_det_at P C m l (raw_packet_modulus_positive q D C S (le_trans le_one_two hq))
    (raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueIdentityDeterminant
