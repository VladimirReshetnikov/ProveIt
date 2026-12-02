import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.GaussianRationalFullReducedSpan
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalRowSpanRewind

/-!
# The scalar determinant of a full-rank Gaussian rational table

The stored weights for the reduced rows represent each coordinate vector.
Rewinding those weights gives coefficients for the original rows. Packing
them as rows of one table gives a left inverse to the original square
table. Determinant multiplicativity identifies the product of their scalar
determinants with one. The computed rank and kernel criterion use the same
row elimination and field equality as the weight construction.
-/

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantFullRank

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums
  (matrixProduct scalarDot scalar_body_at product_lookup subst_matrixProduct subst_scalarData)
open GaussianRationalPivotHistoryCount (allMarked subst_allMarked)
open GaussianRationalRankNullityCriterion
  (rank finalHistory count_full_marked rank_bound hasNonzeroNull deficit_has_nonzero_null)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowSpan (combinationAt column_body_at subst_columnData)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup identityEntries identityRow identity_det_of_entries)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficients expressing the `r`-th coordinate row in the original rows. -/
def inverseRow (A m r : PTm n) : PTm n :=
  GaussianRationalRowSpanRewind.originalWeights A m m m
    (GaussianRationalFullReducedSpan.weights A m m (entry (identityTable m) r))

ipra_subst inverseRow

private def inverseBody : PTm 2 := inverseRow (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Pack the actual coefficient rows in the scalar table representation. -/
def leftInverse (A m : PTm n) : PTm n := sequence inverseBody m (pairT A m)

ipra_subst leftInverse [subst_sequence, subst_pairT]

theorem left_inverse_row (A m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (leftInverse A m) r ≐ inverseRow A m r := by
  refine (sequence_decode inverseBody hr).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![r, pairT A m] inverseBody ≐ _
  simp only [inverseBody, subst_inverseRow, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (inverseRow (var 0) (var 1) (var 2) : PTm 3) with
    [fst_pair A m, snd_pair A m, Prf.eqRefl r] using [subst_inverseRow]

theorem left_inverse_shape (A m : PTm n) : Γ ⊢[PRAAx] shape (leftInverse A m) m m := by
  refine .andI (sequence_length _ _ _) (.allI (.impI ?_))
  let A' := Syn.shift A
  let m' := Syn.shift m
  let r : PTm (n + 1) := var 0
  let Δ := lt r m' :: Γ.map Fm.shift
  let w := GaussianRationalFullReducedSpan.weights A' m' m' (entry (identityTable m') r)
  have len := GaussianRationalRowSpanRewind.rewind_length (Γ := Δ) A' m' m' m' w m'
    (GaussianRationalFullReducedSpan.weights_length _ _ _ _)
  simpa only [Δ, A', m', r, w, Syn.shift, subst_leftInverse, length] using
    (congrFst (left_inverse_row A' m' r (Prf.hyp0 : Δ ⊢[PRAAx] lt r m'))).eqTrans len

private theorem inverse_dot (A m r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] scalarDot (leftInverse A m) A m r j ≐ combinationAt A m (inverseRow A m r) j := by
  unfold scalarDot combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let m' := Syn.shift m
  let r' := Syn.shift r
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k m' :: Γ.map Fm.shift
  have row := left_inverse_row (Γ := Δ) A' m' r' (Order.shift_lt hr).wk
  have scalar := scalar_body_at (Γ := Δ) (leftInverse A' m') A' r' j' k
  have column := column_body_at (Γ := Δ) A' (inverseRow A' m' r') j' k
  simpa only [Δ, A', m', r', j', k, Syn.shift, subst_leftInverse, subst_inverseRow, subst_scalarData, subst_columnData] using
    scalar.eqTrans ((qmul_congr (entry_congr row (.eqRefl _)) (.eqRefl _)).eqTrans column.eqSymm)

private theorem inverse_product_at (A m r j : PTm n) (hA : Γ ⊢[PRAAx] shape A m m)
    (marked : Γ ⊢[PRAAx] allMarked (finalHistory A m m) m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrixProduct (leftInverse A m) A m) r j ≐ delta r j := by
  let v := entry (identityTable m) r
  let w := GaussianRationalFullReducedSpan.weights A m m v
  have coords := GaussianRationalFullReducedSpan.combination_coordinate A m m v j hA marked hj
  have read := (recode_congr (identity_lookup m r j hr hj)).eqTrans (recode_eq _ (delta_canonical r j))
  exact (product_lookup _ _ _ _ _ hr hj).eqTrans ((inverse_dot A m r j hr).eqTrans
    ((GaussianRationalRowSpanRewind.original_column A m m m w j hj).eqTrans (coords.eqTrans read)))

/-- Full computed rank makes the actual product of the coefficient table with the input the identity. -/
theorem left_inverse_entries (A m : PTm n) (hA : Γ ⊢[PRAAx] shape A m m)
    (hRank : Γ ⊢[PRAAx] rank A m m ≐ m) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct (leftInverse A m) A m) m := by
  let mark := count_full_marked (finalHistory A m m) m hRank
  let A' := Syn.shift A
  let m' := Syn.shift m
  have hs : Γ.map Fm.shift ⊢[PRAAx] shape A' m' m' := by
    simpa only [A', m', Fm.shift, Syn.shift, GaussianRationalRowElimination.subst_shape] using hA.shift
  have ms : Γ.map Fm.shift ⊢[PRAAx] allMarked (finalHistory A' m' m') m' := by
    simpa only [A', m', Fm.shift, Syn.shift, subst_allMarked, GaussianRationalRankNullityCriterion.subst_finalHistory]
      using mark.shift
  refine .allI (.impI (.allI (.impI ?_)))
  let A'' := Syn.shift A'
  let m'' := Syn.shift m'
  let r : PTm (n + 1 + 1) := var 1
  let j : PTm (n + 1 + 1) := var 0
  let Δ := lt j m'' :: (lt (var 0) m' :: Γ.map Fm.shift).map Fm.shift
  have rr : Δ ⊢[PRAAx] lt r m'' := by
    simpa only [Δ, r, m'', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one, List.map_cons]
      using (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) m').shift)
  have shapeShift : Δ ⊢[PRAAx] shape A'' m'' m'' := by
    simpa only [Δ, A'', m'', j, Fm.shift, Syn.shift, GaussianRationalRowElimination.subst_shape] using hs.wk.shift.wk
  have markShift : Δ ⊢[PRAAx] allMarked (finalHistory A'' m'' m'') m'' := by
    simpa only [Δ, A'', m'', j, Fm.shift, Syn.shift, subst_allMarked, GaussianRationalRankNullityCriterion.subst_finalHistory]
      using ms.wk.shift.wk
  simpa only [Δ, A'', m'', A', m', r, j, identityRow, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_matrixProduct, subst_leftInverse] using
    inverse_product_at A'' m'' r j shapeShift markShift rr (Prf.hyp0 : Δ ⊢[PRAAx] lt j m'')

/-- The runtime scalar determinant is nonzero at full computed rank. -/
theorem scalar_det_nonzero_of_rank (A m : PTm n) (hA : Γ ⊢[PRAAx] shape A m m)
    (hRank : Γ ⊢[PRAAx] rank A m m ≐ m) : Γ ⊢[PRAAx] neg (scalarDet A m ≐ qzero) := by
  have product := (GaussianScalarDeterminantMultiplication.scalar_det_multiply
    (Γ := Γ) (leftInverse A m) A m).eqSymm.eqTrans
      (identity_det_of_entries _ _ (left_inverse_entries A m hA hRank))
  refine .impI (.impE gaussian_one_nonzero (product.wk.eqSymm.eqTrans ?_))
  exact (qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)

/-- The runtime scalar determinant is nonzero when the exact square table has no nonzero null vector. -/
theorem scalar_det_nonzero_of_trivial_kernel (A m : PTm n) (hA : Γ ⊢[PRAAx] shape A m m)
    (hKernel : Γ ⊢[PRAAx] neg (hasNonzeroNull A m m)) : Γ ⊢[PRAAx] neg (scalarDet A m ≐ qzero) := by
  refine scalar_det_nonzero_of_rank A m hA (.orE (lt_or_eq_of_le (rank_bound A m m)) ?_ Prf.hyp0)
  exact .botE _ (.impE hKernel.wk (deficit_has_nonzero_null A m m hA.wk Prf.hyp0))

theorem actual_trivial_kernel_determinant_nonzero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (shape (var 0) (var 1) (var 1) ⟶ neg (hasNonzeroNull (var 0) (var 1) (var 1)) ⟶
      neg (scalarDet (var 0) (var 1) ≐ qzero)) :=
  closeUniv 2 (.impI (.impI (scalar_det_nonzero_of_trivial_kernel _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantFullRank
