import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivot
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramProjection
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-!
# The first row and diagonal of the pivoted Gram matrix

The determinant-scaled right map and the weighted projection identities now
refer to the same literal Gram cells. The remaining columns are the actual
cleared residuals and the pivot is orthogonal to each of them.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotBlock

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramPivot (pivotChange subst_pivotChange pivot_right_map_first_at pivot_right_map_tail_at)
open TerminalRowGramProjection (dot subst_dot dot_body_at leftColumn rightColumn gramWeight
  gram_weight_at left_column_at right_column_at withParameter with_parameter_at
  columnCombination column_combination_at originalResidualData original_weighted_gram_entry
  original_weighted_projection_orthogonal dot_conjugate
  original_weighted_projection_squared_norm)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalConjugation (point point_mul point_add point_zero point_canonical point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qzero_add)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original first-pivot map applied to the literal original row table. -/
def pivotedColumns (w : PTm 2) (A b k x : PTm n) : PTm n :=
  rightMap A (pivotChange (weightedGram w A b (succ k) x) (succ k)) b (succ k) (succ k)

ipra_subst pivotedColumns [subst_rightMap, subst_pivotChange, subst_weightedGram]

private def pivotColumn (residual : Bool) (j : PTm n) : PTm n := if residual then succ j else zero

private theorem subst_pivotColumn {m : ℕ} (σ : Fin n → PTm m) (p : Bool) (j : PTm n) :
    Syn.subst σ (pivotColumn p j) = pivotColumn p (Syn.subst σ j) := by
  cases p <;> simp only [pivotColumn, Bool.false_eq_true, ite_false, ite_true, PTm.subst_succ, PTm.subst_zero]

private theorem pivot_column_lt (residual : Bool) {j k : PTm n} (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (pivotColumn residual j) (succ k) := by
  cases residual
  · exact Order.lt_succ_of_le (zero_le k)
  · exact Order.lt_succ_of_le hj

private def projectionStream (residual : Bool) : PTm 2 :=
  if residual then columnCombination rightColumn leftColumn else withParameter (withParameter leftColumn)

private def projectionValue (residual : Bool) (G A j r : PTm n) : PTm n :=
  if residual then
    qadd (qmul (cell G zero zero) (cell A r (succ j))) (qmul (qnegative (cell G zero (succ j))) (cell A r zero))
  else cell A r zero

private theorem projection_stream_at (residual : Bool) (w : PTm 2) (A b N x j r : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectionStream residual) r (originalResidualData w A b N x zero (succ j)) ≐
      projectionValue residual (weightedGram w A b N x) A j r := by
  let G := weightedGram w A b N x
  let d := cell G zero zero
  let a := qnegative (cell G zero (succ j))
  let z := pairT A (pairT x (pairT zero (succ j)))
  cases residual
  · exact (with_parameter_at (withParameter leftColumn) r d (pairT a z)).eqTrans
      ((with_parameter_at leftColumn r a z).eqTrans (left_column_at A x zero (succ j) r))
  · exact (column_combination_at rightColumn leftColumn r d a z).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr
        (qmul_congr (.eqRefl _) (right_column_at A x zero (succ j) r))
        (qmul_congr (.eqRefl _) (left_column_at A x zero (succ j) r)))

private theorem point_recode (a : PTm n) : Γ ⊢[PRAAx] point (recode a) ≐ point a :=
  (point_add qzero a).eqTrans ((GaussianRationalSyntheticDivision.qadd_congr point_zero (.eqRefl _)).eqTrans
    (qzero_add _ (point_canonical _)))

private theorem transformed_column_point (residual : Bool) (w : PTm 2) (A b k x j r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] point (cell (pivotedColumns w A b k x) r (pivotColumn residual j)) ≐
      point (projectionValue residual (weightedGram w A b (succ k) x) A j r) := by
  let G := weightedGram w A b (succ k) x
  cases residual
  · exact (point_congr (pivot_right_map_first_at G A b k r hr)).eqTrans (point_recode _)
  · exact point_congr (pivot_right_map_tail_at G A b k r j hr hj)

private theorem transformed_column_mul (residual : Bool) (w : PTm 2) (A b k x j r q : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] qmul q (cell (pivotedColumns w A b k x) r (pivotColumn residual j)) ≐
      qmul q (projectionValue residual (weightedGram w A b (succ k) x) A j r) := by
  let G := weightedGram w A b (succ k) x
  cases residual
  · exact (qmul_congr (.eqRefl _) (pivot_right_map_first_at G A b k r hr)).eqTrans (qmul_recode_right _ _)
  · exact qmul_congr (.eqRefl _) (pivot_right_map_tail_at G A b k r j hr hj)

set_option maxHeartbeats 1000000 in
private theorem pivot_gram_entry (p q : Bool) (w : PTm 2) (A b k x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x)
      (pivotColumn p j) (pivotColumn q j) ≐
      dot (withParameter (withParameter (gramWeight w))) (projectionStream p) (projectionStream q) b
        (originalResidualData w A b (succ k) x zero (succ j)) := by
  let B := pivotedColumns w A b k x
  let u := pivotColumn p j
  let v := pivotColumn q j
  refine (original_weighted_gram_entry w B b (succ k) x (pivot_column_lt p hj) (pivot_column_lt q hj)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ b (pairT B (pairT x (pairT u v))) _ (.allI (.impI ?_)))
  let r : PTm (n + 1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let b' := Syn.shift b
  let k' := Syn.shift k
  let x' := Syn.shift x
  let j' := Syn.shift j
  let B' := pivotedColumns w A' b' k' x'
  let u' := pivotColumn p j'
  let v' := pivotColumn q j'
  let G' := weightedGram w A' b' (succ k') x'
  let d := cell G' zero zero
  let a := qnegative (cell G' zero (succ j'))
  let z := pairT A' (pairT x' (pairT zero (succ j')))
  have weightLeft := gram_weight_at (Γ := Δ) w B' x' u' v' r
  have weightRight := (with_parameter_at (Γ := Δ) (withParameter (gramWeight w)) r d (pairT a z)).eqTrans
    ((with_parameter_at (gramWeight w) r a z).eqTrans (gram_weight_at w A' x' zero (succ j') r))
  have natural := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [weightLeft.eqTrans weightRight.eqSymm]
      using [subst_naturalPoint]
  have left := (point_congr (left_column_at (Γ := Δ) B' x' u' v' r)).eqTrans
    ((transformed_column_point p w A' b' k' x' j' r (Order.shift_lt hj).wk Prf.hyp0).eqTrans
      (point_congr (projection_stream_at p w A' b' (succ k') x' j' r)).eqSymm)
  let c := qmul (naturalPoint (inst2 (withParameter (withParameter (gramWeight w))) r (pairT d (pairT a z))))
    (point (inst2 (projectionStream p) r (pairT d (pairT a z))))
  have e := (qmul_congr (qmul_congr natural left) (right_column_at B' x' u' v' r)).eqTrans
    ((transformed_column_mul q w A' b' k' x' j' r c (Order.shift_lt hj).wk Prf.hyp0).eqTrans
      (qmul_congr (.eqRefl _) (projection_stream_at q w A' b' (succ k') x' j' r).eqSymm))
  simp only [u, v, B, Syn.shift, subst_pairT, subst_pivotedColumns, subst_pivotColumn,
    originalResidualData, subst_weightedGram, subst_cell, subst_qnegative, PTm.subst_zero, PTm.subst_succ,
    dot_body_at]
  exact e

/-- The actual first pivoted Gram row vanishes away from the original pivot. -/
theorem pivot_gram_first_row_zero (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) zero (succ j) ≐ qzero :=
  (pivot_gram_entry false true w A b k x j hj).eqTrans
    (original_weighted_projection_orthogonal w A b (succ k) x zero (succ j)
      (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj))

/-- The original first pivoted Gram column vanishes away from its own row. -/
theorem pivot_gram_first_column_zero (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) (succ j) zero ≐ qzero := by
  let data := originalResidualData w A b (succ k) x zero (succ j)
  let weight := withParameter (withParameter (gramWeight w))
  have zero := original_weighted_projection_orthogonal (Γ := Γ) w A b (succ k) x zero (succ j)
    (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj)
  exact (pivot_gram_entry true false w A b k x j hj).eqTrans
    ((dot_conjugate weight (projectionStream false) (projectionStream true) b data).eqSymm.eqTrans
      ((point_congr zero).eqTrans point_zero))

/-- The squared norm of the actual residual column obeys the cleared projection identity. -/
theorem pivot_gram_tail_diagonal (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    let G := weightedGram w A b (succ k) x
    let d := cell G zero zero
    let a := cell G zero (succ j)
    let q := cell G (succ j) (succ j)
    Γ ⊢[PRAAx] qadd
      (cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) (succ j) (succ j))
      (qmul (qmul (point a) a) d) ≐ qmul (qmul d d) q :=
  (GaussianRationalSyntheticDivision.qadd_congr (pivot_gram_entry true true w A b k x j hj) (.eqRefl _)).eqTrans
    (original_weighted_projection_squared_norm w A b (succ k) x zero (succ j)
      (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj))

/-- The pivoted first Gram diagonal is unchanged, including for a single original column. -/
theorem pivot_gram_first_diagonal (w : PTm 2) (A b k x : PTm n) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) zero zero ≐
      cell (weightedGram w A b (succ k) x) zero zero := by
  let B := pivotedColumns w A b k x
  have hN := Order.lt_succ_of_le (Γ := Γ) (zero_le k)
  refine (original_weighted_gram_entry w B b (succ k) x hN hN).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ (.allI (.impI ?_))).eqTrans
    (original_weighted_gram_entry w A b (succ k) x hN hN).eqSymm
  let r : PTm (n + 1) := var 0
  let A' := Syn.shift A
  let b' := Syn.shift b
  let k' := Syn.shift k
  let x' := Syn.shift x
  let B' := pivotedColumns w A' b' k' x'
  let G' := weightedGram w A' b' (succ k') x'
  let Δ := lt r b' :: Γ.map Fm.shift
  have weight := (gram_weight_at (Γ := Δ) w B' x' zero zero r).eqTrans
    (gram_weight_at w A' x' zero zero r).eqSymm
  have natRead : Δ ⊢[PRAAx] naturalPoint (inst2 (gramWeight w) r (pairT B' (pairT x' (pairT zero zero)))) ≐
      naturalPoint (inst2 (gramWeight w) r (pairT A' (pairT x' (pairT zero zero)))) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [weight] using [subst_naturalPoint]
  have row := pivot_right_map_first_at (Γ := Δ) G' A' b' k' r Prf.hyp0
  have left := (point_congr ((left_column_at (Γ := Δ) B' x' zero zero r).eqTrans row)).eqTrans
    ((point_recode _).eqTrans (point_congr (left_column_at A' x' zero zero r)).eqSymm)
  have right := (right_column_at (Γ := Δ) B' x' zero zero r).eqTrans row
  let c := qmul (naturalPoint (inst2 (gramWeight w) r (pairT A' (pairT x' (pairT zero zero)))))
    (point (inst2 leftColumn r (pairT A' (pairT x' (pairT zero zero)))))
  have e := (qmul_congr (qmul_congr natRead left) right).eqTrans
    ((qmul_recode_right c (cell A' r zero)).eqTrans
      (qmul_congr (.eqRefl _) (right_column_at A' x' zero zero r).eqSymm))
  simpa only [B, B', A', b', k', x', c, Δ, r, Syn.shift, subst_pairT, PTm.subst_zero, subst_pivotedColumns,
    dot_body_at] using e

private def tailBody : PTm 3 := cell (var 2) (var 0) (succ (var 1))

/-- The rectangular table of residual columns after dropping the first column. -/
def tailColumns (B b k : PTm n) : PTm n := table tailBody b k B

ipra_subst tailColumns [subst_table]

theorem tail_columns_at (B b k r j : PTm n) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (tailColumns B b k) r j ≐ cell B r (succ j) := by
  simpa only [tailColumns, tailBody, subst_cell, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup tailBody b k B r j hr hj

/-- The actual Gram of the remaining row table is the positive-index block of the original Gram. -/
theorem tail_weighted_gram_at (w : PTm 2) (B b k x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (tailColumns B b k) b k x) i j ≐
      cell (weightedGram w B b (succ k) x) (succ i) (succ j) := by
  let H := tailColumns B b k
  refine (original_weighted_gram_entry w H b k x hi hj).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ (.allI (.impI ?_))).eqTrans
    (original_weighted_gram_entry w B b (succ k) x (Order.lt_succ_of_le hi) (Order.lt_succ_of_le hj)).eqSymm
  let r : PTm (n + 1) := var 0
  let B' := Syn.shift B
  let b' := Syn.shift b
  let k' := Syn.shift k
  let x' := Syn.shift x
  let i' := Syn.shift i
  let j' := Syn.shift j
  let H' := tailColumns B' b' k'
  let Δ := lt r b' :: Γ.map Fm.shift
  have weight := (gram_weight_at (Γ := Δ) w H' x' i' j' r).eqTrans
    (gram_weight_at w B' x' (succ i') (succ j') r).eqSymm
  have natRead : Δ ⊢[PRAAx] naturalPoint (inst2 (gramWeight w) r (pairT H' (pairT x' (pairT i' j')))) ≐
      naturalPoint (inst2 (gramWeight w) r (pairT B' (pairT x' (pairT (succ i') (succ j'))))) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [weight] using [subst_naturalPoint]
  have left := (left_column_at (Γ := Δ) H' x' i' j' r).eqTrans
    ((tail_columns_at B' b' k' r i' Prf.hyp0 (Order.shift_lt hi).wk).eqTrans
      (left_column_at B' x' (succ i') (succ j') r).eqSymm)
  have right := (right_column_at (Γ := Δ) H' x' i' j' r).eqTrans
    ((tail_columns_at B' b' k' r j' Prf.hyp0 (Order.shift_lt hj).wk).eqTrans
      (right_column_at B' x' (succ i') (succ j') r).eqSymm)
  have e := qmul_congr (qmul_congr natRead (point_congr left)) right
  simpa only [H, H', B', b', k', x', i', j', Δ, r, Syn.shift, subst_pairT, PTm.subst_succ,
    subst_tailColumns, dot_body_at] using e


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotBlock
