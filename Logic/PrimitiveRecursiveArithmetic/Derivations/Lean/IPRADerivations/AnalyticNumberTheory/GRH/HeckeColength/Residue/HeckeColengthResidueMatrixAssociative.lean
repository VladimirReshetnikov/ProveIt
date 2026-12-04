import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixTriple
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative

/-! Associativity of a square coefficient matrix acting on a rectangular family in the monic residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixAssociative

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at dotVectorBody dot_vector_body_at)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProduct residueMatrixProductRect residueMatrixProductDims subst_residueMatrixProductDims
    residue_matrix_product_dims_at)
open HeckeColengthResidueMatrixProductFold (matrix_product_dims_cell_mul_left)
open HeckeColengthResidueMatrixTriple
  (matrixTripleData subst_matrixTripleData matrixTripleBody matrix_triple_col_at residue_matrix_product_dims_right_nested_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueVectorSumFold (leftMultiplyData subst_leftMultiplyData leftMultiplySummand left_multiply_summand_at)
open HeckeColengthResidueVectorSumReading (residue_vector_sum_fold_at)

set_option autoImplicit false
set_option maxHeartbeats 690000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem dims_col_sum_at (q D F S A B E rows n m i j t l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i rows) (ht : Γ ⊢[PRAAx] lt t m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let X := cell (residueMatrixProductDims P C A B rows n m) i t
    let W := cell E t j
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (productVector Q T d X W) l ≐
      rem (ap2 (sumF (colB matrixTripleBody)) n (pairT t (matrixTripleData P C A B E i j l))) Q) := by
  intro C P Q d T X W hl
  let data := dotData P C A B i t zero
  let y := pairT t (matrixTripleData P C A B E i j l)
  have qPos := le_trans le_one_two hq
  have QPos := raw_packet_modulus_positive q D C S qPos
  have commute := monic_raw_product_vector_comm q D F S X W qPos hD
  have split := matrix_product_dims_cell_mul_left P C A B W rows n m i t QPos hi ht
  refine (entry_congr (commute.eqTrans split) (.eqRefl l)).eqTrans
    (residue_vector_sum_fold_at (leftMultiplySummand dotVectorBody) (colB matrixTripleBody) Q d n
      (leftMultiplyData Q T d W data) y l QPos hl (.allI (.impI ?_)))
  let s : PTm (k+1) := var 0
  let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let A' := Syn.shift A
  let B' := Syn.shift B
  let E' := Syn.shift E
  let i' := Syn.shift i
  let j' := Syn.shift j
  let t' := Syn.shift t
  let l' := Syn.shift l
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let data' := dotData P' C' A' B' i' t' zero
  let U := cell A' i' s
  let V := cell B' s t'
  let W' := cell E' t' j'
  let mul := productVector Q' T' d'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    change Δ ⊢[PRAAx] le (num 2) q'
    exact (shift_two_le hq).wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have sumTerm := left_multiply_summand_at (Γ := Δ) dotVectorBody Q' T' d' W' data' s
  have term := dot_vector_body_at (Γ := Δ) P' C' A' B' i' t' s zero
  have changeTerm : Δ ⊢[PRAAx] mul W' (inst2 dotVectorBody s data') ≐ mul W' (mul U V) := by
    unfold mul
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q', .eqRefl T', .eqRefl d', .eqRefl W', term]
  have turn := monic_raw_product_vector_comm q' D' F' S' W' (mul U V) (le_trans le_one_two hq') hD'
  have assoc := monic_raw_residue_tensor_assoc q' D' F' S' U V W' hq' hD' hF'
  have read := (matrix_triple_col_at (Γ := Δ) P' C' A' B' E' i' j' s t' l').eqTrans
    (entry_congr (sumTerm.eqTrans (changeTerm.eqTrans (turn.eqTrans assoc))).eqSymm (.eqRefl l'))
  simpa only [Δ, s, q', D', F', S', P', C', A', B', E', i', j', t', l', Q', d', T', W', data', Q, d, T, W, data, y,
    P, C, Syn.shift, subst_leftMultiplyData, subst_pairT, subst_matrixTripleData, subst_dotData, subst_productTable,
    subst_cell, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord,
    ConciseIPRA.PTm.subst_zero] using read

private theorem dims_left_nested_at (q D F S A B E rows outputRows n m r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i rows) (ho : Γ ⊢[PRAAx] lt i outputRows) (hj : Γ ⊢[PRAAx] lt j r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let X := residueMatrixProductDims P C A B rows n m
    let x := matrixTripleData P C A B E i j l
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C X E outputRows m r) i j) l ≐
      rem (ap2 (sumF (pB matrixTripleBody)) m (pairT n x)) (modulus P)) := by
  intro C P X x hl
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine (residue_matrix_product_dims_at P C X E outputRows m r i j l ho hj hl).eqTrans ?_
  refine rem_sum_congr dotBody (pB matrixTripleBody) (dotData P C X E i j l) (pairT n x) m
    (Common.pos_of_one_le pos) (.allI (.impI ?_))
  let t : PTm (k+1) := var 0
  let rows' := Syn.shift rows
  let n' := Syn.shift n
  let m' := Syn.shift m
  let Δ := lt t m' :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let A' := Syn.shift A
  let B' := Syn.shift B
  let E' := Syn.shift E
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let X' := residueMatrixProductDims P' C' A' B' rows' n' m'
  let x' := matrixTripleData P' C' A' B' E' i' j' l'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    change Δ ⊢[PRAAx] le (num 2) q'
    exact (shift_two_le hq).wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have live : Δ ⊢[PRAAx] lt l' (width P') := by
    simpa only [Δ, q', D', F', S', C', P', C, P, l', Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using (Order.shift_lt hl).wk
  have col := dims_col_sum_at q' D' F' S' A' B' E' rows' n' m' i' j' t l' hq' hD' hF' (Order.shift_lt hi).wk Prf.hyp0 live
  have read := (dot_body_at (Γ := Δ) P' C' X' E' i' j' t l').eqTrans (col.eqTrans
    (congrAp2 remF (pB_at matrixTripleBody t n' x').eqSymm (.eqRefl (modulus P'))))
  have positive := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
  simpa only [Δ, t, rows', n', m', q', D', F', S', P', C', A', B', E', i', j', l', X', x', P, C, X, x, Syn.shift,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_residueMatrixProductDims, subst_dotData, subst_pairT,
    subst_matrixTripleData, modulus, subst_fstT, subst_sndT] using
      rem_eq_of_eq_rem (Common.pos_of_one_le positive) read

/-- Ordinary associativity for independently bounded packed matrix dimensions. -/
theorem monic_residue_matrix_product_dims_assoc_at (q D F S A B E rows n m r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProductDims P C
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul (mul A B rows n m) E rows m r) i j) l ≐
      entry (cell (mul A (mul B E n m r) rows n r) i j) l) := by
  intro C P mul hl
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have left := dims_left_nested_at q D F S A B E rows rows n m r i j l hq hD hF hi hi hj hl
  have right := residue_matrix_product_dims_right_nested_at P C A B E rows n n m r i j l pos hi (le_refl n) hj hl
  have swap := congrAp2 remF (fubini (Γ := Γ) matrixTripleBody n m (matrixTripleData P C A B E i j l)) (.eqRefl (modulus P))
  exact left.eqTrans (swap.eqSymm.eqTrans right.eqSymm)


/-- The active row basis may be shorter than the original ambient width.
Its two matrix parentheses still read the same double summation. -/
theorem monic_residue_matrix_product_two_width_assoc_at (q D F S A B E n m r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hm : Γ ⊢[PRAAx] le n m) (hj : Γ ⊢[PRAAx] lt j r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProductRect P C
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul (mul A B n m) E m r) i j) l ≐
      entry (cell (mul A (mul B E m r) n r) i j) l) := by
  intro C P mul hl
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have left := dims_left_nested_at q D F S A B E n m n m r i j l hq hD hF hi (lt_of_lt_of_le hi hm) hj hl
  have right := residue_matrix_product_dims_right_nested_at P C A B E n m n m r i j l pos hi hm hj hl
  have swap := congrAp2 remF (fubini (Γ := Γ) matrixTripleBody n m (matrixTripleData P C A B E i j l)) (.eqRefl (modulus P))
  exact left.eqTrans (swap.eqSymm.eqTrans right.eqSymm)


/-- The two parentheses of the literal monic matrix product agree at
all live output coordinates. Both read the same double summation. -/
theorem monic_residue_matrix_product_rect_assoc_at (q D F S A B E n r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProductRect P C
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul (residueMatrixProduct P C A B n) E n r) i j) l ≐
      entry (cell (mul A (mul B E n r) n r) i j) l) := by
  exact monic_residue_matrix_product_two_width_assoc_at q D F S A B E n n r i j l hq hD hF hi (le_refl n) hj

theorem monic_residue_matrix_product_assoc_at (q D F S A B E n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := residueMatrixProduct P C
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (mul (mul A B n) E n) i j) l ≐
      entry (cell (mul A (mul B E n) n) i j) l) :=
  monic_residue_matrix_product_rect_assoc_at q D F S A B E n n i j l hq hD hF hi hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixAssociative
