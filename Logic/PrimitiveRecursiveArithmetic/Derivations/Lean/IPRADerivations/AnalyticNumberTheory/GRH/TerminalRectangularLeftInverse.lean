import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant

/-!
# The exact left inverse of a full-column-rank rectangular table

Compute each coefficient row by rewinding the full reduced row span, using the
original row count. Multiplication with the original table returns the square
identity on its column coordinates.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRectangularLeftInverse

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalFullReducedSpan (weights combination_coordinate)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPivotHistoryCount (allMarked subst_allMarked)
open GaussianRationalRankNullityCriterion (rank finalHistory subst_finalHistory count_full_marked)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRowSpan (combinationAt column_body_at subst_columnData)
open GaussianRationalRowSpanRewind (originalWeights original_column)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup identityRow identityEntries identity_det_of_entries)
open GaussianScalarRectangularDeterminant (rectangularProduct subst_rectangularProduct rectangular_product_lookup)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inverseRow (A R N i : PTm n) : PTm n :=
  originalWeights A R N N (weights A R N (entry (identityTable N) i))

ipra_subst inverseRow

private def inverseBody : PTm 2 := inverseRow (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- A rectangular left inverse, computed from the original row and column dimensions. -/
def rectangularLeftInverse (A R N : PTm n) : PTm n := sequence inverseBody N (pairT A (pairT R N))

ipra_subst rectangularLeftInverse [subst_sequence, subst_pairT]

private theorem inverse_row_at (A R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rectangularLeftInverse A R N) i ≐ inverseRow A R N i := by
  refine (sequence_decode inverseBody hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT A (pairT R N)] inverseBody ≐ _
  simp only [inverseBody, subst_inverseRow, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have pair := snd_pair (Γ := Γ) A (pairT R N)
  ipra_congr (inverseRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A (pairT R N), pair.fstE, pair.sndE, .eqRefl i]

private theorem inverse_dot (A R N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scalarDot (rectangularLeftInverse A R N) A R i j ≐ combinationAt A R (inverseRow A R N i) j := by
  unfold scalarDot combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let u : PTm (n+1) := var 0
  let Δ := lt u (sh R) :: Γ.map Fm.shift
  have row := inverse_row_at (Γ := Δ) (sh A) (sh R) (sh N) (sh i) (Order.shift_lt hi).wk
  have scalar := scalar_body_at (Γ := Δ) (rectangularLeftInverse (sh A) (sh R) (sh N)) (sh A) (sh i) (sh j) u
  have column := column_body_at (Γ := Δ) (sh A) (inverseRow (sh A) (sh R) (sh N) (sh i)) (sh j) u
  simpa only [Δ, sh, u, Syn.shift, subst_rectangularLeftInverse, subst_inverseRow, subst_scalarData,
    subst_columnData] using scalar.eqTrans ((qmul_congr (entry_congr row (.eqRefl _)) (.eqRefl _)).eqTrans column.eqSymm)

private theorem rectangular_inverse_product_at (A R N i j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (marked : Γ ⊢[PRAAx] allMarked (finalHistory A R N) N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rectangularProduct (rectangularLeftInverse A R N) A R N) i j ≐ delta i j := by
  let v := entry (identityTable N) i
  let w := weights A R N v
  have coords := combination_coordinate A R N v j hA marked hj
  have read := (recode_congr (identity_lookup N i j hi hj)).eqTrans
    (recode_eq _ (GaussianRationalFiberVandermonde.delta_canonical i j))
  exact (rectangular_product_lookup _ _ _ _ _ _ hi hj).eqTrans ((inverse_dot A R N i j hi).eqTrans
    ((original_column A R N N w j hj).eqTrans (coords.eqTrans read)))

/-- Full column rank gives identity entries in the rectangular product. -/
theorem rectangular_left_inverse_entries (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hRank : Γ ⊢[PRAAx] rank A R N ≐ N) :
    Γ ⊢[PRAAx] identityEntries (rectangularProduct (rectangularLeftInverse A R N) A R N) N := by
  have mark := count_full_marked (finalHistory A R N) N hRank
  unfold identityEntries identityRow
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh N) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh N) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift N))).wk
  have hj : Δ ⊢[PRAAx] lt j (sh N) := Prf.hyp0
  have hs : Δ ⊢[PRAAx] shape (sh A) (sh R) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_shape] using hA.shift.wk.shift.wk
  have ms : Δ ⊢[PRAAx] allMarked (finalHistory (sh A) (sh R) (sh N)) (sh N) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_allMarked, subst_finalHistory] using mark.shift.wk.shift.wk
  simpa only [Δ, sh, i, j, Syn.shift, Syn.subst_var, subst_rectangularProduct, subst_rectangularLeftInverse,
    GaussianPolynomialDeterminantTerms.subst_cell] using rectangular_inverse_product_at (sh A) (sh R) (sh N) i j hs ms hi hj

/-- The exact product of this left inverse with its original table has determinant one. -/
theorem rectangular_left_inverse_det (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hRank : Γ ⊢[PRAAx] rank A R N ≐ N) :
    Γ ⊢[PRAAx] scalarDet (rectangularProduct (rectangularLeftInverse A R N) A R N) N ≐ qone :=
  identity_det_of_entries _ _ (rectangular_left_inverse_entries A R N hA hRank)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRectangularLeftInverse
