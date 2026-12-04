import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! Contract the original edge pairing and its near inverse through
their common edge coordinates, in the monic residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingNearInverse

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_dims_assoc_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatricesDims subst_equalResidueMatricesDims
  residue_matrix_product_dims_congr_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthResidueMatrixRelation (matrixEntryDimsContext shiftThree matrix_entry_dims_row_bound
  matrix_entry_dims_column_bound matrix_entry_dims_digit_bound matrix_entry_dims_hyp
  equal_residue_matrices_dims_intro equal_residue_matrices_dims_refl)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def transposeBody : PTm 3 := cell (var 2) (var 1) (var 0)

private def transpose (A rows cols : PTm k) : PTm k := table transposeBody cols rows A
ipra_subst transpose [subst_table]

/-- The left and right incidence terms use the original row and
column order in opposite directions. -/
private theorem transpose_at (A rows cols i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i cols) (hj : Γ ⊢[PRAAx] lt j rows) :
    Γ ⊢[PRAAx] cell (transpose A rows cols) i j ≐ cell A j i := by
  simpa only [transpose, transposeBody, subst_cell, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup transposeBody cols rows A i j hi hj

/-- Move the common edge contraction between the incidence matrices.
When the edgewise factors have been multiplied or cancelled in the
same basis, `middle` is their exact product modulo the packet modulus. -/
theorem monic_edge_pairing_near_inverse_at (q D F S Q R L K middle ambient n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let A := transpose Q ambient n
    let B := transpose R n ambient
    let mul := residueMatrixProductDims P C
    let Add := mul A L n ambient ambient
    let Inv := mul K B ambient ambient n
    (Γ ⊢[PRAAx] equalResidueMatricesDims (modulus P) (width P) ambient ambient
      (mul L K ambient ambient ambient) middle) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul Add Inv n ambient n) i j) l ≐
      entry (cell (mul A (mul middle B ambient ambient n) n ambient n) i j) l) := by
  intro C P A B mul Add Inv cancel hl
  let d := width P
  let u := modulus P
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have inner : Γ ⊢[PRAAx] equalResidueMatricesDims u d ambient n
      (mul L Inv ambient ambient n) (mul middle B ambient ambient n) := by
    refine equal_residue_matrices_dims_intro u d ambient n _ _ ?_
    let Δ := matrixEntryDimsContext d ambient n Γ
    let q' := shiftThree q
    let D' := shiftThree D
    let F' := shiftThree F
    let S' := shiftThree S
    let L' := shiftThree L
    let K' := shiftThree K
    let R' := shiftThree R
    let m' := shiftThree ambient
    let n' := shiftThree n
    let middle' := shiftThree middle
    let C' := monicProductWord q' D' F'
    let P' := rawPacketFromTensor q' D' C' S'
    let u' := modulus P'
    let d' := width P'
    let mul' := residueMatrixProductDims P' C'
    let B' := transpose R' n' m'
    have hq' : Δ ⊢[PRAAx] le two q' := by
      simpa only [q', shiftThree, Syn.shift, Fm.shift, subst_le, two, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d ambient n hq
    have hD' : Δ ⊢[PRAAx] le one D' := by
      simpa only [D', shiftThree, Syn.shift, Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using matrix_entry_dims_hyp d ambient n hD
    have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
      simpa only [q', D', F', shiftThree, Syn.shift, Fm.shift, subst_lt, pw, subst_ap2] using
        matrix_entry_dims_hyp d ambient n hF
    have hi' : Δ ⊢[PRAAx] lt (var 2) m' := matrix_entry_dims_row_bound d ambient n
    have hj' : Δ ⊢[PRAAx] lt (var 1) n' := matrix_entry_dims_column_bound d ambient n
    have hl' : Δ ⊢[PRAAx] lt (var 0) d' := by
      simpa only [d, P, C, d', P', C', q', D', F', S', shiftThree, Syn.shift, width, subst_fstT, subst_sndT,
        subst_rawPacketFromTensor, subst_monicProductWord] using matrix_entry_dims_digit_bound d ambient n (Γ := Γ)
    have cancel' : Δ ⊢[PRAAx] equalResidueMatricesDims u' d' m' m'
        (mul' L' K' m' m' m') middle' := by
      simpa only [u, d, P, C, u', d', P', C', q', D', F', S', m', L', K', middle', mul, mul',
        shiftThree, Syn.shift, Fm.shift, subst_equalResidueMatricesDims, subst_residueMatrixProductDims,
        modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord] using
          matrix_entry_dims_hyp d ambient n cancel
    have assoc := monic_residue_matrix_product_dims_assoc_at q' D' F' S' L' K' B' m' m' m' n'
      (var 2) (var 1) (var 0) hq' hD' hF' hi' hj' hl'
    have pos' := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
    have replace := residue_matrix_product_dims_congr_at P' C' (mul' L' K' m' m' m') B'
      middle' B' m' m' n' (var 2) (var 1) (var 0) pos' hi' hj' hl' cancel'
      (equal_residue_matrices_dims_refl u' d' m' n' B')
    have finish := congrAp2 remF (assoc.eqSymm.eqTrans replace) (.eqRefl u')
    simpa only [u, d, P, C, Inv, B, mul, u', d', P', C', q', D', F', S', L', K', R', middle', m', n', B', mul',
      shiftThree, Syn.shift, subst_residueMatrixProductDims, subst_transpose, modulus, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using finish
  have assoc := monic_residue_matrix_product_dims_assoc_at q D F S A L Inv n ambient ambient n
    i j l hq hD hF hi hj hl
  have replace := residue_matrix_product_dims_congr_at P C A (mul L Inv ambient ambient n)
    A (mul middle B ambient ambient n) n ambient n i j l pos hi hj hl
    (equal_residue_matrices_dims_refl u d n ambient A) inner
  exact assoc.eqTrans replace

/-- The ordinary product of the transposed incidence matrices reads
the original left-inverse product with the two output indices exchanged. -/
theorem monic_transposed_incidence_product_at (q D F S Q R ambient n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProductDims P C
    let A := transpose Q ambient n
    let B := transpose R n ambient
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul A B n ambient n) i j) l ≐
      entry (cell (mul R Q n ambient n) j i) l) := by
  intro C P mul A B hl
  have pos := raw_packet_modulus_positive q D C S hq
  refine (residue_matrix_product_dims_at P C A B n ambient n i j l hi hj hl).eqTrans
    (Prf.eqTrans ?_ (residue_matrix_product_dims_at P C R Q n ambient n j i l hj hi hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C A B i j l) (dotData P C R Q j i l) ambient
    (Common.pos_of_one_le pos) (.allI (.impI ?_))
  let s : PTm (k+1) := var 0
  let m' := Syn.shift ambient
  let n' := Syn.shift n
  let Δ := lt s m' :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let Q' := Syn.shift Q
  let R' := Syn.shift R
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let A' := transpose Q' m' n'
  let B' := transpose R' n' m'
  let u' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let X := cell Q' s i'
  let Y := cell R' j' s
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have a := transpose_at Q' m' n' i' s (Order.shift_lt hi).wk (Γ := Δ) Prf.hyp0
  have b := transpose_at R' n' m' s j' (Γ := Δ) Prf.hyp0 (Order.shift_lt hj).wk
  have args : Δ ⊢[PRAAx] productVector u' T' d' (cell A' i' s) (cell B' s j') ≐ productVector u' T' d' X Y := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl u', .eqRefl T', .eqRefl d', a, b]
  have comm := monic_raw_product_vector_comm q' D' F' S' X Y hq' hD'
  have same := (dot_body_at (Γ := Δ) P' C' A' B' i' j' s l').eqTrans
    ((entry_congr (args.eqTrans comm) (.eqRefl l')).eqTrans (dot_body_at P' C' R' Q' j' i' s l').eqSymm)
  simpa only [Δ, s, m', n', q', D', F', S', Q', R', i', j', l', C', P', u', A', B', C, P, A, B, Syn.shift,
    subst_monicProductWord, subst_rawPacketFromTensor, subst_transpose, subst_dotData, modulus, subst_fstT,
    subst_sndT] using congrAp2 remF same (.eqRefl u')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgePairingNearInverse
