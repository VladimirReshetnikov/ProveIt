import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-!
# A square table with independent rows has nonzero scalar determinant

The actual left inverse of the transpose transposes to a right inverse
of the original table. Bounded scalar-product congruence supplies the
entries of this right-inverse equation. The determinant is therefore
nonzero by multiplicativity and the scalar identity determinant.
-/

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRowRank

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums
  (matrixProduct scalarDot scalar_body_at product_lookup subst_scalarData subst_matrixProduct)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup transpose_shape)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantFullRank (leftInverse subst_leftInverse left_inverse_entries)
open GaussianScalarIdentityDeterminant (identityRow identityEntries identity_entry_at identity_det_of_entries)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two bounded indices of a Gaussian identity entry can be exchanged. -/
theorem swap_delta (r j : PTm n) : Γ ⊢[PRAAx] delta r j ≐ delta j r := by
  refine .orE (eq_or_ne r j) ?_ ?_
  · exact (delta_equal r j Prf.hyp0).eqTrans
      (delta_equal j r (Prf.hyp0 : (r ≐ j) :: Γ ⊢[PRAAx] r ≐ j).eqSymm).eqSymm
  · exact (delta_unequal r j Prf.hyp0).eqTrans (delta_unequal j r (Order.ne_symm Prf.hyp0)).eqSymm

private theorem transpose_product_dot (A B m r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] scalarDot A (transpose B m m) m r j ≐ scalarDot B (transpose A m m) m j r := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let r' := Syn.shift r
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k m' :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k m' := Prf.hyp0
  have l := (scalar_body_at (Γ := Δ) A' (transpose B' m' m') r' j' k).eqTrans
    (qmul_congr (.eqRefl _) (transpose_lookup B' m' m' k j' hk (Order.shift_lt hj).wk))
  have q := (scalar_body_at (Γ := Δ) B' (transpose A' m' m') j' r' k).eqTrans
    (qmul_congr (.eqRefl _) (transpose_lookup A' m' m' k r' hk (Order.shift_lt hr).wk))
  simpa only [Δ, A', B', m', r', j', k, Syn.shift, subst_scalarData, subst_transpose] using
    l.eqTrans ((qmul_commutative _ _).eqTrans q.eqSymm)

private def rightInverse (A m : PTm n) : PTm n :=
  transpose (leftInverse (transpose A m m) m) m m

ipra_subst rightInverse [subst_transpose, subst_leftInverse]

private theorem right_inverse_at (A m r j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct A (rightInverse A m) m) r j ≐ delta r j := by
  let T := transpose A m m
  let B := leftInverse T m
  have identity := left_inverse_entries T m (transpose_shape A m m) h
  have e := (product_lookup B T m j r hj hr).eqSymm.eqTrans
    ((identity_entry_at (matrixProduct B T m) m j r identity hj hr).eqTrans (swap_delta j r))
  exact (product_lookup A (rightInverse A m) m r j hr hj).eqTrans
    ((transpose_product_dot A B m r j hr hj).eqTrans e)

private theorem right_inverse_entries (A m : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct A (rightInverse A m) m) m := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let m' := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m' :: List.map Fm.shift (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
  have hr : Δ ⊢[PRAAx] lt (var 1) m' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
  have rk : Δ ⊢[PRAAx] rank (transpose A' m' m') m' m' ≐ m' := by
    simpa only [Δ, A', m', List.map_cons, Fm.shift, Fm.subst_eq, Syn.shift, subst_rank, subst_transpose]
      using h.shift.shift.wk.wk
  simpa only [Δ, A', m', identityRow, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_matrixProduct, subst_rightInverse] using right_inverse_at A' m' (var 1) (var 0) rk hr hj

/-- Full computed rank of the transpose proves nonvanishing of the original scalar determinant. -/
theorem scalar_det_nonzero_of_row_rank (A m : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose A m m) m m ≐ m) : Γ ⊢[PRAAx] neg (scalarDet A m ≐ qzero) := by
  have product := (GaussianScalarDeterminantMultiplication.scalar_det_multiply A (rightInverse A m) m).eqSymm.eqTrans
    (identity_det_of_entries _ _ (right_inverse_entries A m h))
  refine .impI (.impE gaussian_one_nonzero (product.wk.eqSymm.eqTrans ?_))
  exact (qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem actual_row_rank_determinant_nonzero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (rank (transpose (var 0) (var 1) (var 1)) (var 1) (var 1) ≐ var 1 ⟶
      neg (scalarDet (var 0) (var 1) ≐ qzero)) :=
  closeUniv 2 (.impI (scalar_det_nonzero_of_row_rank _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRowRank
