import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalFirstBlockDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivotBlock

/-!
# Removing the first scalar block of the original pivoted Gram

The lower-right block is the weighted Gram of the actual residual columns,
in their original order. The exact determinant scale is retained in the
recurrence.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotDeterminant

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramPivot (original_pivot_gram_determinant)
open TerminalRowGramProjection (weighted_gram_diagonal_real)
open TerminalRowGramPivotBlock (pivotedColumns subst_pivotedColumns pivot_gram_first_row_zero
  pivot_gram_first_diagonal tailColumns subst_tailColumns tail_weighted_gram_at)
open TerminalFirstBlockDeterminant (tailTable subst_tailTable tail_lookup zeroAfterFirstColumn
  scalar_det_first_block)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_power)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalValueEquality (value_equal_of_code)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual cleared residual columns in the original positive-index order. -/
def residualColumns (w : PTm 2) (A b k x : PTm n) : PTm n :=
  tailColumns (pivotedColumns w A b k x) b k

ipra_subst residualColumns [subst_tailColumns, subst_pivotedColumns]

private theorem residual_gram_cells (w : PTm 2) (B b k x : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (tailTable (weightedGram w B b (succ k) x) k)
      (weightedGram w (tailColumns B b k) b k x) k := by
  refine .allI (.impI (.allI (.impI ?_)))
  let k' := Syn.shift (Syn.shift k)
  let B' := Syn.shift (Syn.shift B)
  let b' := Syn.shift (Syn.shift b)
  let x' := Syn.shift (Syn.shift x)
  let Δ := lt (var 0) k' :: List.map Fm.shift (lt (var 0) (Syn.shift k) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) k' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift k) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) k' := Prf.hyp0
  have e := (tail_lookup (weightedGram w B' b' (succ k') x') k' (var 1) (var 0) hi hj).eqTrans
    (tail_weighted_gram_at w B' b' k' x' (var 1) (var 0) hi hj).eqSymm
  simpa only [Δ, k', b', B', x', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, PTm.subst_succ,
    subst_tailTable, subst_weightedGram, subst_tailColumns] using (value_equal_of_code e)

/-- The pivoted determinant is its first scalar pivot times the actual residual determinant. -/
theorem pivot_gram_block_determinant (w : PTm 2) (A b k x : PTm n) :
    let N := succ k
    let d := cell (weightedGram w A b N x) zero zero
    Γ ⊢[PRAAx] scalarDet (weightedGram w (pivotedColumns w A b k x) b N x) N ≐
      qmul d (scalarDet (weightedGram w (residualColumns w A b k x) b k x) k) := by
  intro N d
  let B := pivotedColumns w A b k x
  let H := weightedGram w B b N x
  have zeros : Γ ⊢[PRAAx] zeroAfterFirstColumn H k zero := by
    refine .allI (.impI ?_)
    simpa only [H, B, N, Syn.shift, subst_weightedGram, subst_pivotedColumns, PTm.subst_succ,
      PTm.subst_zero] using
      pivot_gram_first_row_zero w (Syn.shift A) (Syn.shift b) (Syn.shift k) (Syn.shift x) (var 0) Prf.hyp0
  exact (scalar_det_first_block H k zeros).eqTrans
    (qmul_congr (pivot_gram_first_diagonal w A b k x)
      (scalar_det_congr _ _ _ (residual_gram_cells w B b k x)))

/-- One exact fraction-free determinant step on the original weighted row table. -/
theorem original_weighted_gram_residual_determinant (w : PTm 2) (A b k x : PTm n) :
    let G := weightedGram w A b (succ k) x
    let d := cell G zero zero
    Γ ⊢[PRAAx] qmul (power d (k+k)) (scalarDet G (succ k)) ≐
      qmul d (scalarDet (weightedGram w (residualColumns w A b k x) b k x) k) := by
  intro G d
  have hd := weighted_gram_diagonal_real (Γ := Γ) w A b (succ k) x zero (Order.lt_succ_of_le (zero_le k))
  have pow : Γ ⊢[PRAAx] power (point d) k ≐ power d k := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [hd, .eqRefl k] using [subst_power]
  have scale := (qmul_congr ((point_power d k).eqTrans pow) (.eqRefl _)).eqTrans (power_add d k k).eqSymm
  exact (qmul_congr scale.eqSymm (.eqRefl _)).eqTrans
    ((original_pivot_gram_determinant w A b k x).eqSymm.eqTrans (pivot_gram_block_determinant w A b k x))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotDeterminant
