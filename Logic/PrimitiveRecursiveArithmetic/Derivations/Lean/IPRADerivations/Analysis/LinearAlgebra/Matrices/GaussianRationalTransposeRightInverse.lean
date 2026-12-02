import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRowRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightInverseRank

/-!
# The transpose of a full-rank square table has an actual right inverse

Transpose the checked left-inverse table of the original. The finite
scalar dot product reverses the order of the two transposed factors,
and the result is the identity entry as read by `rightMap`.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalTransposeRightInverse

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalMatrixFiniteSums (matrixProduct scalarDot scalar_body_at product_lookup subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup transpose_shape)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminantFullRank (leftInverse subst_leftInverse left_inverse_entries)
open GaussianScalarDeterminantRowRank (swap_delta)
open GaussianScalarIdentityDeterminant (identity_entry_at)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transposing both factors reverses the order of a bounded scalar product. -/
theorem scalar_dot_transpose_both (A B V i j : PTm n) (hi : Γ ⊢[PRAAx] lt i V)
    (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] scalarDot (transpose A V V) (transpose B V V) V i j ≐ scalarDot B A V j i := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let B' := Syn.shift B
  let V' := Syn.shift V
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k V' :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k V' := Prf.hyp0
  have a := transpose_lookup (Γ := Δ) A' V' V' i' k (Order.shift_lt hi).wk hk
  have b := transpose_lookup (Γ := Δ) B' V' V' k j' hk (Order.shift_lt hj).wk
  have left := (scalar_body_at _ _ _ _ _).eqTrans (qmul_congr a b)
  have right := (scalar_body_at (Γ := Δ) B' A' j' i' k).eqSymm
  simpa only [Syn.shift, subst_scalarData, subst_transpose, Δ, A', B', V', i', j', k] using
    left.eqTrans ((qmul_commutative _ _).eqTrans right)

/-- The computed right inverse for the transpose of a square table. -/
def transposeRightInverse (C V : PTm n) : PTm n :=
  transpose (leftInverse C V) V V

ipra_subst transposeRightInverse [subst_transpose, subst_leftInverse]

theorem transpose_right_inverse_shape (C V : PTm n) :
    Γ ⊢[PRAAx] shape (transposeRightInverse C V) V V :=
  transpose_shape (leftInverse C V) V V

/-- The actual right-map product reads the literal identity entry at each bounded cell. -/
theorem transpose_right_inverse_cell (C V i j : PTm n) (hC : Γ ⊢[PRAAx] shape C V V)
    (hrank : Γ ⊢[PRAAx] rank C V V ≐ V) (hi : Γ ⊢[PRAAx] lt i V) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] cell (rightMap (transpose C V V) (transposeRightInverse C V) V V V) i j ≐ delta i j := by
  let L := leftInverse C V
  have h := identity_entry_at (matrixProduct L C V) V j i (left_inverse_entries C V hC hrank) hj hi
  exact (right_map_cell (transpose C V V) (transposeRightInverse C V) V V V i j hi hj).eqTrans
    ((scalar_dot_transpose_both C L V i j hi hj).eqTrans
      ((product_lookup L C V j i hj hi).eqSymm.eqTrans (h.eqTrans (swap_delta j i))))

/-- Full computed rank supplies a checked right-inverse certificate for the transposed frame. -/
theorem transpose_right_inverse_identity (C V : PTm n) (hC : Γ ⊢[PRAAx] shape C V V)
    (hrank : Γ ⊢[PRAAx] rank C V V ≐ V) :
    Γ ⊢[PRAAx] identityCells (rightMap (transpose C V V) (transposeRightInverse C V) V V V) V := by
  refine .allI (.impI (.allI (.impI ?_)))
  let C' := Syn.shift (Syn.shift C)
  let V' := Syn.shift (Syn.shift V)
  let Δ := lt (var 0) V' :: (lt (var 0) (Syn.shift V) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 1) V' :=
    (Order.shift_lt (Γ := lt (var 0) (Syn.shift V) :: Γ.map Fm.shift)
      (a := var 0) (b := Syn.shift V) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) V' := Prf.hyp0
  have hs : Δ ⊢[PRAAx] shape C' V' V' := by
    simpa only [Δ, C', V', List.map_cons, Fm.shift, Syn.shift, subst_shape]
      using hC.shift.shift.wk.wk
  have rk : Δ ⊢[PRAAx] rank C' V' V' ≐ V' := by
    simpa only [Δ, C', V', List.map_cons, Fm.shift, Fm.subst_eq, Syn.shift, subst_rank]
      using hrank.shift.shift.wk.wk
  have read := (recode_congr (transpose_right_inverse_cell C' V' (var 1) (var 0) hs rk hi hj)).eqTrans
    (recode_eq _ (delta_canonical (var 1) (var 0)))
  simpa only [Δ, C', V', Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_rightMap, subst_transpose, subst_transposeRightInverse] using read

theorem actual_transpose_right_inverse_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (shape (var 0) (var 1) (var 1) ⟶ rank (var 0) (var 1) (var 1) ≐ var 1 ⟶
      identityCells (rightMap (transpose (var 0) (var 1) (var 1))
        (transposeRightInverse (var 0) (var 1)) (var 1) (var 1) (var 1)) (var 1)) :=
  closeUniv 2 (.impI (.impI (transpose_right_inverse_identity _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalTransposeRightInverse
