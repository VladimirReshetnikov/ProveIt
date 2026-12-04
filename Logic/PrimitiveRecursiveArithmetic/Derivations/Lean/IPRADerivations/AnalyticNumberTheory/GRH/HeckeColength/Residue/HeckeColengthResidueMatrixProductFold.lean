import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-! Read a packed residue matrix product as an exact fold of row terms. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixProductFold

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at dotVectorBody dot_vector_body_at)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProduct residueMatrixProductRect residueMatrixProductDims
    subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthResidueVectorSumFold
  (leftMultiplyData leftMultiplySummand residueVectorSumFold subst_residueVectorSumFold product_vector_sum_fold_right)
open HeckeColengthResidueVectorSumReading (residue_vector_sum_fold_at)
open TerminalJetResidueProducts (equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Fold the literal residue vector summands of the given matrix cell. -/
def matrixCellSum (P C M A n i j : PTm k) : PTm k :=
  residueVectorSumFold dotVectorBody (modulus P) (width P) n (dotData P C M A i j zero)
ipra_subst matrixCellSum [subst_residueVectorSumFold, subst_dotData, modulus, width, subst_fstT, subst_sndT]

/-- A matrix-product cell has the same coordinates as the additive
fold of its exact residue product terms. -/
theorem matrix_product_dims_cell_sum_at (P C M A rows n r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i rows)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C M A rows n r) i j) l ≐
      entry (matrixCellSum P C M A n i j) l := by
  have folded := residue_vector_sum_fold_at dotVectorBody dotBody (modulus P) (width P) n
    (dotData P C M A i j zero) (dotData P C M A i j l) l hq hl (by
      refine .allI (.impI ?_)
      let s : PTm (k+1) := var 0
      let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
      let P' := Syn.shift P
      let C' := Syn.shift C
      let M' := Syn.shift M
      let A' := Syn.shift A
      let i' := Syn.shift i
      let j' := Syn.shift j
      let l' := Syn.shift l
      have read := (dot_body_at (Γ := Δ) P' C' M' A' i' j' s l').eqTrans
        (entry_congr (dot_vector_body_at P' C' M' A' i' j' s zero).eqSymm (.eqRefl l'))
      simpa only [Δ, s, P', C', M', A', i', j', l', Syn.shift, subst_dotData, ConciseIPRA.PTm.subst_zero] using read)
  exact (residue_matrix_product_dims_at P C M A rows n r i j l hi hj hl).eqTrans folded.eqSymm

/-- The fold can replace the packed product cell inside a further
multiplication in the same residue basis. -/
theorem matrix_product_dims_cell_sum_residues (P C M A rows n r i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] equalResidues (modulus P) (width P) (cell (residueMatrixProductDims P C M A rows n r) i j)
      (matrixCellSum P C M A n i j) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let C' := Syn.shift C
  let M' := Syn.shift M
  let A' := Syn.shift A
  let rows' := Syn.shift rows
  let n' := Syn.shift n
  let r' := Syn.shift r
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift (width P)) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, P', Syn.shift, modulus, subst_fstT, subst_sndT] using (Order.shift_one_le hq).wk
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (width P)))
  have read := matrix_product_dims_cell_sum_at P' C' M' A' rows' n' r' i' j' l hq' (Order.shift_lt hi).wk (Order.shift_lt hj).wk hl
  simpa only [Δ, P', C', M', A', rows', n', r', i', j', l, Syn.shift, subst_cell, subst_residueMatrixProductDims,
    subst_matrixCellSum, modulus, subst_fstT, subst_sndT] using congrAp2 remF read (.eqRefl (modulus P'))

/-- Multiplying a packed matrix cell on the left distributes over its
actual residue summands. -/
theorem matrix_product_dims_cell_mul_left (P C M A U rows n r i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j r) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector q T d U (cell (residueMatrixProductDims P C M A rows n r) i j) ≐
      residueVectorSumFold (leftMultiplySummand dotVectorBody) q d n
        (leftMultiplyData q T d U (dotData P C M A i j zero)) := by
  intro q d T
  have replace := product_vector_congr_residues q T d U (cell (residueMatrixProductDims P C M A rows n r) i j)
    U (matrixCellSum P C M A n i j) hq (.allI (.impI (.eqRefl _)))
    (matrix_product_dims_cell_sum_residues P C M A rows n r i j hq hi hj)
  exact replace.eqTrans (product_vector_sum_fold_right dotVectorBody q T d U n (dotData P C M A i j zero) hq)

theorem matrix_product_rect_cell_sum_at (P C M A n r i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C M A n r) i j) l ≐
      entry (matrixCellSum P C M A n i j) l :=
  matrix_product_dims_cell_sum_at P C M A n n r i j l hq hi hj hl

theorem matrix_product_rect_cell_sum_residues (P C M A n r i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] equalResidues (modulus P) (width P) (cell (residueMatrixProductRect P C M A n r) i j)
      (matrixCellSum P C M A n i j) :=
  matrix_product_dims_cell_sum_residues P C M A n n r i j hq hi hj

theorem matrix_product_rect_cell_mul_left (P C M A U n r i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector q T d U (cell (residueMatrixProductRect P C M A n r) i j) ≐
      residueVectorSumFold (leftMultiplySummand dotVectorBody) q d n
        (leftMultiplyData q T d U (dotData P C M A i j zero)) :=
  matrix_product_dims_cell_mul_left P C M A U n n r i j hq hi hj

theorem matrix_product_cell_sum_at (P C M A n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C M A n) i j) l ≐
      entry (matrixCellSum P C M A n i j) l :=
  matrix_product_rect_cell_sum_at P C M A n n i j l hq hi hj hl

theorem matrix_product_cell_sum_residues (P C M A n i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] equalResidues (modulus P) (width P) (cell (residueMatrixProduct P C M A n) i j)
      (matrixCellSum P C M A n i j) :=
  matrix_product_rect_cell_sum_residues P C M A n n i j hq hi hj

theorem matrix_product_cell_mul_left (P C M A U n i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector q T d U (cell (residueMatrixProduct P C M A n) i j) ≐
      residueVectorSumFold (leftMultiplySummand dotVectorBody) q d n
        (leftMultiplyData q T d U (dotData P C M A i j zero)) :=
  matrix_product_rect_cell_mul_left P C M A U n n i j hq hi hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixProductFold
