import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProductFold
import IPRADerivations.Core.Fubini

/-! The original packed right-associated product reads a finite double sum. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixTriple

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at dotVectorBody dot_vector_body_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProduct residueMatrixProductRect residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthResidueMatrixProductFold (matrix_product_dims_cell_mul_left)
open HeckeColengthResidueVectorSumFold
  (leftMultiplyData subst_leftMultiplyData leftMultiplySummand left_multiply_summand_at)
open HeckeColengthResidueVectorSumReading (residue_vector_sum_fold_at)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Data for the exact three-factor double sum. -/
def matrixTripleData (P C A B E i j l : PTm k) : PTm k := pairVector 7 ![P,C,A,B,E,i,j,l]
ipra_subst matrixTripleData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 8) : PTm k := pairVectorField 7 x i
private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 8) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 7 x i

/-- Read the three original matrix factors at their exact row and column
addresses, with the two inner factors multiplied first. -/
def matrixTripleTerm (P C A B E i j s t l : PTm k) : PTm k :=
  let mul := productVector (modulus P) (productTable P C) (width P)
  entry (mul (cell A i s) (mul (cell B s t) (cell E t j))) l
ipra_subst matrixTripleTerm [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry, subst_productVector,
  modulus, width, subst_fstT, subst_sndT, subst_productTable, subst_cell]

/-- The two-index summand compiled with the shared packet and matrices. -/
def matrixTripleBody : PTm 3 :=
  let x := var 2
  matrixTripleTerm (field x 0) (field x 1) (field x 2) (field x 3) (field x 4)
    (field x 5) (field x 6) (var 0) (var 1) (field x 7)

private theorem triple_body_at (P C A B E i j s t l : PTm k) :
    Γ ⊢[PRAAx] inst3 matrixTripleBody s t (matrixTripleData P C A B E i j l) ≐ matrixTripleTerm P C A B E i j s t l := by
  simp only [matrixTripleBody, inst3, subst_matrixTripleTerm, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let read (r : Fin 8) : Γ ⊢[PRAAx] field (matrixTripleData P C A B E i j l) r ≐ ![P,C,A,B,E,i,j,l] r :=
    pairVectorField_eq 7 ![P,C,A,B,E,i,j,l] (.eqRefl _) r
  ipra_congr (matrixTripleTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, .eqRefl s, .eqRefl t, read 7]

/-- Read the row-oriented term used by the ordinary Fubini program. -/
theorem matrix_triple_row_at (P C A B E i j s t l : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB matrixTripleBody) t (pairT s (matrixTripleData P C A B E i j l)) ≐
      matrixTripleTerm P C A B E i j s t l := by
  rw [inst2_rowB]
  exact (congrInst3 _ (fst_pair _ _) (.eqRefl t) (snd_pair _ _)).eqTrans (triple_body_at P C A B E i j s t l)

/-- Read the column-oriented term used by the ordinary Fubini program. -/
theorem matrix_triple_col_at (P C A B E i j s t l : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB matrixTripleBody) s (pairT t (matrixTripleData P C A B E i j l)) ≐
      matrixTripleTerm P C A B E i j s t l := by
  rw [inst2_colB]
  exact (congrInst3 _ (.eqRefl s) (fst_pair _ _) (snd_pair _ _)).eqTrans (triple_body_at P C A B E i j s t l)

/-- Multiplication through one packed matrix-product cell reads a single
ordinary sum of the literal three-factor terms. -/
theorem matrix_triple_dims_row_sum_at (P C A B E rows n r i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hs : Γ ⊢[PRAAx] lt s rows)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    let U := cell A i s
    let X := cell (residueMatrixProductDims P C B E rows n r) s j
    Γ ⊢[PRAAx] entry (productVector q T d U X) l ≐
      rem (ap2 (sumF (rowB matrixTripleBody)) n (pairT s (matrixTripleData P C A B E i j l))) q := by
  intro q d T U X
  let data := dotData P C B E s j zero
  let y := pairT s (matrixTripleData P C A B E i j l)
  have split := matrix_product_dims_cell_mul_left P C B E U rows n r s j hq hs hj
  refine (entry_congr split (.eqRefl l)).eqTrans
    (residue_vector_sum_fold_at (leftMultiplySummand dotVectorBody) (rowB matrixTripleBody) q d n
      (leftMultiplyData q T d U data) y l hq hl (.allI (.impI ?_)))
  let t : PTm (k+1) := var 0
  let Δ := lt t (Syn.shift n) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let B' := Syn.shift B
  let E' := Syn.shift E
  let i' := Syn.shift i
  let j' := Syn.shift j
  let s' := Syn.shift s
  let l' := Syn.shift l
  let q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let U' := cell A' i' s'
  let data' := dotData P' C' B' E' s' j' zero
  have sumTerm := left_multiply_summand_at (Γ := Δ) dotVectorBody q' T' d' U' data' t
  have term := dot_vector_body_at (Γ := Δ) P' C' B' E' s' j' t zero
  have changeTerm : Δ ⊢[PRAAx] productVector q' T' d' U' (inst2 dotVectorBody t data') ≐
      productVector q' T' d' U' (productVector q' T' d' (cell B' s' t) (cell E' t j')) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q', .eqRefl T', .eqRefl d', .eqRefl U', term]
  have read := (matrix_triple_row_at (Γ := Δ) P' C' A' B' E' i' j' s' t l').eqTrans
    (entry_congr (sumTerm.eqTrans changeTerm).eqSymm (.eqRefl l'))
  simpa only [Δ, t, P', C', A', B', E', i', j', s', l', q', d', T', U', data', q, d, T, U, data, y,
    Syn.shift, subst_leftMultiplyData, subst_pairT, subst_matrixTripleData, subst_dotData, subst_productTable,
    subst_cell, modulus, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using read

/-- The packed right-associated matrix product reads the corresponding
ordinary double sum modulo the same packet modulus. -/
theorem residue_matrix_product_dims_right_nested_at (P C A B E rows innerRows n m r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i rows) (hm : Γ ⊢[PRAAx] le n innerRows)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let X := residueMatrixProductDims P C B E innerRows m r
    let x := matrixTripleData P C A B E i j l
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C A X rows n r) i j) l ≐
      rem (ap2 (sumF (oB matrixTripleBody)) n (pairT m x)) (modulus P) := by
  intro X x
  refine (residue_matrix_product_dims_at P C A X rows n r i j l hi hj hl).eqTrans ?_
  refine rem_sum_congr dotBody (oB matrixTripleBody) (dotData P C A X i j l) (pairT m x) n
    (Common.pos_of_one_le hq) (.allI (.impI ?_))
  let s : PTm (k+1) := var 0
  let innerRows' := Syn.shift innerRows
  let n' := Syn.shift n
  let r' := Syn.shift r
  let m' := Syn.shift m
  let Δ := lt s n' :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let B' := Syn.shift B
  let E' := Syn.shift E
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let X' := residueMatrixProductDims P' C' B' E' innerRows' m' r'
  let x' := matrixTripleData P' C' A' B' E' i' j' l'
  have pos : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, P', Syn.shift, modulus, subst_fstT, subst_sndT] using (Order.shift_one_le hq).wk
  have live : Δ ⊢[PRAAx] lt l' (width P') := by
    simpa only [Δ, P', l', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
  have hs : Δ ⊢[PRAAx] lt s innerRows' := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hm).wk
  have row := matrix_triple_dims_row_sum_at (Γ := Δ) P' C' A' B' E' innerRows' m' r' i' j' s l' pos hs (Order.shift_lt hj).wk live
  have read := (dot_body_at (Γ := Δ) P' C' A' X' i' j' s l').eqTrans (row.eqTrans
    (congrAp2 remF (oB_at matrixTripleBody s m' x').eqSymm (.eqRefl (modulus P'))))
  simpa only [Δ, s, innerRows', n', r', m', P', C', A', B', E', i', j', l', X', x', X, x, Syn.shift, subst_residueMatrixProductDims,
    subst_dotData, subst_pairT, subst_matrixTripleData, modulus, subst_fstT, subst_sndT] using
      rem_eq_of_eq_rem (Common.pos_of_one_le pos) read

/-- The packed right-associated matrix product reads the corresponding
ordinary double sum modulo the same packet modulus. -/
theorem matrix_triple_rect_row_sum_at (P C A B E n r i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hs : Γ ⊢[PRAAx] lt s n)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    let U := cell A i s
    let X := cell (residueMatrixProductRect P C B E n r) s j
    Γ ⊢[PRAAx] entry (productVector q T d U X) l ≐
      rem (ap2 (sumF (rowB matrixTripleBody)) n (pairT s (matrixTripleData P C A B E i j l))) q :=
  matrix_triple_dims_row_sum_at P C A B E n n r i j s l hq hs hj hl

theorem residue_matrix_product_two_width_right_nested_at (P C A B E n m r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hm : Γ ⊢[PRAAx] le n m)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let X := residueMatrixProductRect P C B E m r
    let x := matrixTripleData P C A B E i j l
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C A X n r) i j) l ≐
      rem (ap2 (sumF (oB matrixTripleBody)) n (pairT m x)) (modulus P) :=
  residue_matrix_product_dims_right_nested_at P C A B E n m n m r i j l hq hi hm hj hl

theorem residue_matrix_product_rect_right_nested_at (P C A B E n r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let X := residueMatrixProductRect P C B E n r
    let x := matrixTripleData P C A B E i j l
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C A X n r) i j) l ≐
      rem (ap2 (sumF (oB matrixTripleBody)) n (pairT n x)) (modulus P) := by
  exact residue_matrix_product_two_width_right_nested_at P C A B E n n r i j l hq hi (le_refl n) hj hl

theorem matrix_triple_row_sum_at (P C A B E n i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hs : Γ ⊢[PRAAx] lt s n)
    (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    let U := cell A i s
    let X := cell (residueMatrixProduct P C B E n) s j
    Γ ⊢[PRAAx] entry (productVector q T d U X) l ≐
      rem (ap2 (sumF (rowB matrixTripleBody)) n (pairT s (matrixTripleData P C A B E i j l))) q :=
  matrix_triple_rect_row_sum_at P C A B E n n i j s l hq hs hj hl

theorem residue_matrix_product_right_nested_at (P C A B E n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let X := residueMatrixProduct P C B E n
    let x := matrixTripleData P C A B E i j l
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C A X n) i j) l ≐
      rem (ap2 (sumF (oB matrixTripleBody)) n (pairT n x)) (modulus P) :=
  residue_matrix_product_rect_right_nested_at P C A B E n n i j l hq hi hj hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixTriple
