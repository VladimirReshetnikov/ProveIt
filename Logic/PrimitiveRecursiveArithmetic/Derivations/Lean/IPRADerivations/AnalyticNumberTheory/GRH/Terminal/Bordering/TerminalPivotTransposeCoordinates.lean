import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPivotRowBasis
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-!
# The transpose of the computed pivot basis reads its coefficient vector

Each retained original column gives a Kronecker delta row in the transpose.
At the selected pivot column, the literal dot product returns that coefficient.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPivotTransposeCoordinates

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalMatrixFiniteSums (deltaSum deltaBody delta_body_at sum_delta)
open GaussianRationalPivotColumnRestriction (retainedColumn retained_count retained_column_marked)
open GaussianRationalPivotHistoryCount (markedBody)
open GaussianRationalPivotRowBasis (pivotRows subst_pivotRows rowIndex pivot_rows_lookup)
open GaussianRationalRankNullityCriterion
  (rank subst_rank finalHistory subst_finalHistory marked_cell reader reader_at)
open GaussianRationalRowElimination (shape subst_shape rowDot dotBody dotData subst_dotData dot_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original column of the `i`th pivot in column order. -/
def pivotColumn (A m V i : PTm n) : PTm n := retainedColumn (finalHistory A m V) V i

ipra_subst pivotColumn [subst_finalHistory, subst_sel]

/-- The selected pivot column belongs to the literal original width. -/
theorem pivot_column_live (A m V i : PTm n) (hi : Γ ⊢[PRAAx] lt i (rank A m V)) :
    Γ ⊢[PRAAx] lt (pivotColumn A m V i) V :=
  (sel_spec markedBody (lt_congr (.eqRefl _) (retained_count (finalHistory A m V) V).eqSymm hi)).andE₁

private theorem pivot_delta (A m V i j : PTm n) (hA : Γ ⊢[PRAAx] shape A m V)
    (hi : Γ ⊢[PRAAx] lt i (rank A m V)) (hj : Γ ⊢[PRAAx] lt j (rank A m V)) :
    Γ ⊢[PRAAx] recode (cell (pivotRows A m V) i (pivotColumn A m V j)) ≐ delta j i := by
  let H := finalHistory A m V
  let I := pivotColumn A m V i
  let J := pivotColumn A m V j
  have ci := lt_congr (.eqRefl _) (retained_count H V).eqSymm hi
  have cj := lt_congr (.eqRefl _) (retained_count H V).eqSymm hj
  have tagi := retained_column_marked H V i ci
  have tagj := retained_column_marked H V j cj
  have ri := (sel_spec markedBody ci).andE₂.andE₂
  have rj := (sel_spec markedBody cj).andE₂.andE₂
  have step := (recode_congr (entry_congr (pivot_rows_lookup A m V i hi) (.eqRefl J))).eqTrans
    (marked_cell A m V I J hA (pivot_column_live A m V i hi) (pivot_column_live A m V j hj) tagi tagj)
  refine step.eqTrans (.orE (eq_or_ne j i) ?_ ?_)
  · have eq : (j ≐ i) :: Γ ⊢[PRAAx] J ≐ I := by
      ipra_congr (pivotColumn (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl A, .eqRefl m, .eqRefl V, Prf.hyp0]
    exact (delta_equal I J eq.eqSymm).eqTrans (delta_equal j i Prf.hyp0).eqSymm
  · have ne : neg (j ≐ i) :: Γ ⊢[PRAAx] neg (I ≐ J) := by
      refine .impI (.impE Prf.hyp1 ?_)
      have same : (I ≐ J) :: neg (j ≐ i) :: Γ ⊢[PRAAx]
          LeanProofs.IPRA.Foundations.FilteredEnumeration.rank markedBody I H ≐
            LeanProofs.IPRA.Foundations.FilteredEnumeration.rank markedBody J H := by
        ipra_congr (LeanProofs.IPRA.Foundations.FilteredEnumeration.rank markedBody (var 0) (var 1) : PTm 2)
          with [Prf.hyp0, .eqRefl H] using [LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, subst_ap2]
      exact rj.wk.wk.eqSymm.eqTrans (same.eqSymm.eqTrans ri.wk.wk)
    exact (delta_unequal I J ne).eqTrans (delta_unequal j i Prf.hyp0).eqSymm

/-- Applying the pivot basis transpose at a recorded pivot column reads the canonicalized coefficient. -/
theorem pivot_transpose_dot (A m V l j : PTm n) (hA : Γ ⊢[PRAAx] shape A m V)
    (hj : Γ ⊢[PRAAx] lt j (rank A m V)) :
    let k := rank A m V
    Γ ⊢[PRAAx] rowDot (transpose (pivotRows A m V) k V) k l (pivotColumn A m V j) ≐
      recode (LeanProofs.IPRA.Foundations.MasterCertificate.entry l j) := by
  intro k
  let T := transpose (pivotRows A m V) k V
  let J := pivotColumn A m V j
  have hd : Γ ⊢[PRAAx] rowDot T k l J ≐ deltaSum reader k j l := by
    unfold rowDot deltaSum
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A' := Syn.shift A
    let m' := Syn.shift m
    let V' := Syn.shift V
    let l' := Syn.shift l
    let j' := Syn.shift j
    let k' := rank A' m' V'
    let T' := transpose (pivotRows A' m' V') k' V'
    let J' := pivotColumn A' m' V' j'
    let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) k' := by
      simpa only [Δ, k, k', A', m', V', Syn.shift, subst_rank] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k))
    have hj' : Δ ⊢[PRAAx] lt j' k' := by
      simpa only [Δ, k, k', A', m', V', j', Syn.shift, subst_rank] using
        (Order.shift_lt hj).wk (ψ := lt (var 0) (Syn.shift k))
    have shape' : Δ ⊢[PRAAx] shape A' m' V' := by
      simpa only [Δ, A', m', V', Fm.shift, Syn.shift, subst_shape] using hA.shift.wk
    have read := transpose_lookup (pivotRows A' m' V') k' V' J' (var 0)
      (pivot_column_live A' m' V' j' hj') hi
    have low := (dot_body_at (Γ := Δ) T' l' J' (var 0)).eqTrans
      ((qmul_congr read (.eqRefl _)).eqTrans ((qmul_recode_left _ _).eqSymm.eqTrans
        (qmul_congr (pivot_delta A' m' V' (var 0) j' shape' hi hj') (.eqRefl _))))
    have high := delta_body_at (Γ := Δ) reader j' (var 0) l'
    simp only [reader_at] at high
    simpa only [Δ, A', m', V', l', j', k', T', J', T, J, k, Syn.shift, subst_transpose, subst_pivotRows,
      subst_rank, subst_pivotColumn, subst_dotData, subst_pairT, reader_at] using low.eqTrans high.eqSymm
  exact hd.eqTrans (by simpa only [reader_at] using GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) reader k j l hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPivotTransposeCoordinates
