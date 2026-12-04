import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawGridReal
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRealGridPullback
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalPivotTransposeCoordinates

/-!
# Full column rank of the exact restricted source grid

Use the pivot basis of the original raw value grid and the same transpose
restriction used in the ambient Gram estimate. The pullback of a right null
vector must vanish. Its live pivot columns then recover all coefficients.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedRank

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table_length table_row_length)
open GaussianRationalFreeColumnVector (nonzeroVector subst_nonzeroVector)
open GaussianRationalHorner (qzero)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows pivot_rows_null_iff)
open GaussianRationalRankNullityCriterion (rank subst_rank rank_bound deficit_has_nonzero_null zeroVector zero_nonzero_absurd)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape pullback pullback_at right_map_null_iff)
open GaussianRationalRowElimination (shape subst_shape nullRows subst_nullRows)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianTranslatedNonconstant (recode subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid)
open TerminalPivotTransposeCoordinates (pivotColumn pivot_column_live pivot_transpose_dot)
open TerminalRealGridPullback (null_pullback_entry_zero)
open TerminalRealPivotRows (realMatrix subst_realMatrix pivot_rows_real)
open TerminalSourceFamilyTable (familyAt profile subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon subst_rawCoefficientHorizon)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)
open TerminalSourceRawGridGram (rawSourceGrid)
open TerminalSourceRawGridReal (raw_grid_cell_real)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst rawSourceGrid [subst_fillingGrid, subst_diagramPolynomials, subst_length, subst_familyAt,
  subst_profile, subst_columnCount, subst_rawFibreMarking, subst_rawCoefficientHorizon,
  subst_diagramRadix, PTm.subst_succ]

/-- The literal raw grid has its generated rectangular dimensions. -/
theorem raw_source_grid_shape (D U S r c : PTm n) :
    Γ ⊢[PRAAx] shape (rawSourceGrid D U S r c) (length (familyAt S (succ r) c))
      (succ (rawCoefficientHorizon D U S r c)) := by
  refine .andI (table_length _ _ _ _) (.allI (.impI ?_))
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let r' := Syn.shift r
  let c' := Syn.shift c
  let m' := length (familyAt S' (succ r') c')
  let V' := succ (rawCoefficientHorizon D' U' S' r' c')
  let Δ := lt (var 0) m' :: Γ.map Fm.shift
  have atRow : Δ ⊢[PRAAx] length (entry (rawSourceGrid D' U' S' r' c') (var 0)) ≐ V' :=
    table_row_length _ _ _ _ _ (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) m')
  simpa only [Δ, D', U', S', r', c', m', V', Syn.shift, subst_rawSourceGrid, subst_rawCoefficientHorizon,
    subst_length, subst_familyAt, PTm.subst_succ] using atRow

/-- The literal raw grid is real at every live index. -/
theorem raw_source_grid_real (D U S r c : PTm n) :
    Γ ⊢[PRAAx] realMatrix (rawSourceGrid D U S r c) (length (familyAt S (succ r) c))
      (succ (rawCoefficientHorizon D U S r c)) := by
  unfold realMatrix
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let M := length (familyAt S (succ r) c)
  let K := succ (rawCoefficientHorizon D U S r c)
  let Δ := lt j (sh K) :: (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift).map Fm.shift
  have im : Δ ⊢[PRAAx] lt i (sh M) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift M))).wk
  have hi : Δ ⊢[PRAAx] lt i (length (familyAt (sh S) (succ (sh r)) (sh c))) := by
    simpa only [M, sh, Syn.shift, subst_length, subst_familyAt, PTm.subst_succ] using im
  have hj : Δ ⊢[PRAAx] lt j (succ (rawCoefficientHorizon (sh D) (sh U) (sh S) (sh r) (sh c))) := by
    simpa only [Δ, K, sh, Syn.shift, PTm.subst_succ, subst_rawCoefficientHorizon] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh K))
  have h := raw_grid_cell_real (Γ := Δ) (sh D) (sh U) (sh S) (sh r) (sh c) i j hi hj
  simpa only [Δ, i, j, M, K, sh, Syn.shift, Syn.subst_var, subst_rawSourceGrid,
    GaussianPolynomialDeterminantTerms.subst_cell, GaussianRationalConjugation.subst_point] using h

private theorem restricted_null_zero_at (B m V l j : PTm n)
    (shapeB : Γ ⊢[PRAAx] shape B m V) (realB : Γ ⊢[PRAAx] realMatrix B m V)
    (hj : Γ ⊢[PRAAx] lt j (rank B m V)) :
    let k := rank B m V
    let W := pivotRows B m V
    let T := transpose W k V
    let A := rightMap B T m V k
    (Γ ⊢[PRAAx] nullRows A m k l) → (Γ ⊢[PRAAx] recode (entry l j) ≐ qzero) := by
  intro k W T A nul
  let U := pullback T V k l
  have wnul := (pivot_rows_null_iff B m V U shapeB).iffMpr ((right_map_null_iff B T m V k l).iffMp nul)
  let J := pivotColumn B m V j
  have live := pivot_column_live B m V j hj
  have zeroAt := null_pullback_entry_zero W k V l J (pivot_rows_real B m V realB shapeB) wnul live
  exact (pivot_transpose_dot B m V l j shapeB hj).eqSymm.eqTrans
    ((pullback_at T V k l J live).eqSymm.eqTrans zeroAt)

private theorem restricted_null_zero (B m V l : PTm n)
    (shapeB : Γ ⊢[PRAAx] shape B m V) (realB : Γ ⊢[PRAAx] realMatrix B m V) :
    let k := rank B m V
    let A := rightMap B (transpose (pivotRows B m V) k V) m V k
    (Γ ⊢[PRAAx] nullRows A m k l) → (Γ ⊢[PRAAx] zeroVector l k) := by
  intro k A nul
  unfold zeroVector
  refine .allI (.impI ?_)
  let B' := Syn.shift B
  let m' := Syn.shift m
  let V' := Syn.shift V
  let l' := Syn.shift l
  let k' := rank B' m' V'
  let A' := rightMap B' (transpose (pivotRows B' m' V') k' V') m' V' k'
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have shape' : Δ ⊢[PRAAx] shape B' m' V' := by
    simpa only [Δ, B', m', V', Fm.shift, Syn.shift, subst_shape] using shapeB.shift.wk
  have real' : Δ ⊢[PRAAx] realMatrix B' m' V' := by
    simpa only [Δ, B', m', V', Fm.shift, Syn.shift, subst_realMatrix] using realB.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 0) k' := by
    simpa only [Δ, k, k', B', m', V', Syn.shift, subst_rank] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k))
  have nul' : Δ ⊢[PRAAx] nullRows A' m' k' l' := by
    simpa only [Δ, A', A, B', m', V', l', k', k, Fm.shift, Syn.shift, subst_nullRows, subst_rightMap,
      subst_transpose, subst_pivotRows, subst_rank] using nul.shift.wk
  exact restricted_null_zero_at B' m' V' l' (var 0) shape' real' hi nul'

/-- A real table restricted along the transpose of its computed pivot rows has full column rank. -/
theorem real_pivot_restriction_rank (B m V : PTm n) (hB : Γ ⊢[PRAAx] shape B m V)
    (real : Γ ⊢[PRAAx] realMatrix B m V) :
    let k := rank B m V
    let A := rightMap B (transpose (pivotRows B m V) k V) m V k
    Γ ⊢[PRAAx] rank A m k ≐ k := by
  intro k A
  refine .orE (lt_or_eq_of_le (rank_bound A m k)) ?_ Prf.hyp0
  let Δ := lt (rank A m k) k :: Γ
  have existsNull := deficit_has_nonzero_null A m k (right_map_shape (Γ := Δ) _ _ _ _ _) Prf.hyp0
  refine .botE _ (.exE existsNull ?_)
  let Ξ := ((length (var 0) ≐ Syn.shift k) ⋏ (nonzeroVector (var 0) (Syn.shift k) ⋏
    nullRows (Syn.shift A) (Syn.shift m) (Syn.shift k) (var 0))) :: Δ.map Fm.shift
  let B' := Syn.shift B
  let m' := Syn.shift m
  let V' := Syn.shift V
  let l : PTm (n+1) := var 0
  let k' := rank B' m' V'
  let A' := rightMap B' (transpose (pivotRows B' m' V') k' V') m' V' k'
  have hB' : Ξ ⊢[PRAAx] shape B' m' V' := by
    simpa only [Ξ, B', m', V', Fm.shift, Syn.shift, subst_shape] using hB.wk.shift.wk
  have real' : Ξ ⊢[PRAAx] realMatrix B' m' V' := by
    simpa only [Ξ, B', m', V', Fm.shift, Syn.shift, subst_realMatrix] using real.wk.shift.wk
  have nul' : Ξ ⊢[PRAAx] nullRows A' m' k' l := by
    have v : Ξ ⊢[PRAAx] nullRows (Syn.shift A) (Syn.shift m) (Syn.shift k) (var 0) :=
      Prf.hyp0.andE₂.andE₂
    simpa only [A', A, B', m', V', k', k, l, Syn.shift, subst_rightMap,
      subst_transpose, subst_pivotRows, subst_rank] using v
  have nz : Ξ ⊢[PRAAx] nonzeroVector l k' := by
    have v : Ξ ⊢[PRAAx] nonzeroVector (var 0) (Syn.shift k) := Prf.hyp0.andE₂.andE₁
    simpa only [k, k', B', m', V', l, Syn.shift, subst_rank] using v
  exact zero_nonzero_absurd l k' (restricted_null_zero B' m' V' l hB' real' nul') nz

/-- The exact restricted matrix in the weighted Gram estimate has full column rank. -/
theorem raw_source_grid_restricted_rank (D U S r c : PTm n) :
    let m := length (familyAt S (succ r) c)
    let V := succ (rawCoefficientHorizon D U S r c)
    let B := rawSourceGrid D U S r c
    let k := rank B m V
    let A := rightMap B (transpose (pivotRows B m V) k V) m V k
    Γ ⊢[PRAAx] rank A m k ≐ k :=
  real_pivot_restriction_rank _ _ _ (raw_source_grid_shape D U S r c) (raw_source_grid_real D U S r c)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedRank
