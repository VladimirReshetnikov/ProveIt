import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarRectangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-!
# The actual weighted Gaussian Gram table

The row weights are natural numerators, as in the terminal support
bound. Form the weighted conjugate transpose and apply the existing
rectangular right map. The Gram cells are the actual finite sums
over the original weighted rows.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell right_map_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point subst_point)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum sum_congr_bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (subst_scalarData scalar_body_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightedEntry (w : PTm 2) (A x i r : PTm n) : PTm n :=
  qmul (naturalPoint (inst2 w r x)) (point (cell A r i))

ipra_subst weightedEntry [subst_qmul, subst_naturalPoint, subst_inst2, subst_point, subst_cell]

private def weightedAdjointBody (w : PTm 2) : PTm 3 :=
  weightedEntry w (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

/-- The weighted conjugate transpose of a `b`-by-`N` row table. -/
def weightedAdjoint (w : PTm 2) (A b N x : PTm n) : PTm n := table (weightedAdjointBody w) N b (pairT A x)

ipra_subst weightedAdjoint [subst_table, subst_pairT]

/-- A weighted adjoint cell uses the weight of its original row. -/
theorem weighted_adjoint_at (w : PTm 2) (A b N x : PTm n) {i r : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint w A b N x) i r ≐
      qmul (naturalPoint (inst2 w r x)) (point (cell A r i)) := by
  refine (table_lookup (weightedAdjointBody w) N b (pairT A x) i r hi hr).eqTrans ?_
  simp only [weightedAdjointBody, subst_weightedEntry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  change Γ ⊢[PRAAx] _ ≐ weightedEntry w A x i r
  ipra_congr (weightedEntry w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair A x, snd_pair A x, .eqRefl i, .eqRefl r] using [subst_weightedEntry]

/-- The Gram matrix of the original weighted rows. -/
def weightedGram (w : PTm 2) (A b N x : PTm n) : PTm n :=
  rightMap (weightedAdjoint w A b N x) A N b N

ipra_subst weightedGram [subst_rightMap, subst_weightedAdjoint]

theorem weighted_gram_shape (w : PTm 2) (A b N x : PTm n) : Γ ⊢[PRAAx] shape (weightedGram w A b N x) N N :=
  right_map_shape _ _ _ _ _

private def gramTerm (w : PTm 2) (A x i j r : PTm n) : PTm n :=
  qmul (weightedEntry w A x i r) (cell A r j)

ipra_subst gramTerm [subst_qmul, subst_weightedEntry, subst_cell]

private def gramData (A x i j : PTm n) : PTm n := pairT A (pairT x (pairT i j))

ipra_subst gramData [subst_pairT]

private def gramBody (w : PTm 2) : PTm 2 :=
  gramTerm w (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

/-- The independently compiled finite sum over weighted rows contributing to a Gram cell. -/
def gramEntry (w : PTm 2) (A b x i j : PTm n) : PTm n := sum (gramBody w) b (gramData A x i j)

private theorem gram_term_at (w : PTm 2) (A x i j r : PTm n) :
    Γ ⊢[PRAAx] inst2 (gramBody w) r (gramData A x i j) ≐ gramTerm w A x i j r := by
  let d := gramData A x i j
  have outer : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT x (pairT i j) := snd_pair _ _
  have tail := (congrSnd rest).eqTrans (snd_pair x (pairT i j))
  change Γ ⊢[PRAAx] Syn.subst ![r, d] (gramBody w) ≐ _
  simp only [gramBody, subst_gramTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (gramTerm w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [outer, (congrFst rest).eqTrans (fst_pair _ _), (congrFst tail).eqTrans (fst_pair _ _),
      (congrSnd tail).eqTrans (snd_pair _ _), .eqRefl r] using [subst_gramTerm]

/-- Each Gram entry is the actual weighted Hermitian sum over the original row indices. -/
theorem weighted_gram_at (w : PTm 2) (A b N x : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (weightedGram w A b N x) i j ≐ gramEntry w A b x i j := by
  refine (right_map_cell (weightedAdjoint w A b N x) A N b N i j hi hj).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ sum (gramBody w) b (gramData A x i j)
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  have left := scalar_body_at (Γ := Δ) (weightedAdjoint w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x))
    (Syn.shift A) (Syn.shift i) (Syn.shift j) (var 0)
  have read := weighted_adjoint_at (Γ := Δ) w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
    (Order.shift_lt hi).wk Prf.hyp0
  have right := gram_term_at (Γ := Δ) w (Syn.shift A) (Syn.shift x) (Syn.shift i) (Syn.shift j) (var 0)
  simpa only [Δ, Syn.shift, subst_scalarData, subst_gramData, subst_weightedAdjoint] using
    left.eqTrans ((qmul_congr read (.eqRefl _)).eqTrans right.eqSymm)

open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (rectangularProduct rectangular_product_lookup subst_rectangularProduct orderedSum determinant_ordered_sum)

/-- The actual weighted Gram determinant has the rectangular ordered-choice expansion. -/
theorem weighted_gram_ordered_sum (w : PTm 2) (A b N x : PTm n) :
    Γ ⊢[PRAAx] scalarDet (weightedGram w A b N x) N ≐ orderedSum (weightedAdjoint w A b N x) A b N := by
  refine (scalar_det_congr _ _ N (?_ : Γ ⊢[PRAAx]
    scalarCellsEqual (weightedGram w A b N x) (rectangularProduct (weightedAdjoint w A b N x) A b N) N)).eqTrans
    (determinant_ordered_sum _ _ _ _)
  refine .allI (.impI (.allI (.impI ?_)))
  let N' := Syn.shift (Syn.shift N)
  let b' := Syn.shift (Syn.shift b)
  let A' := Syn.shift (Syn.shift A)
  let x' := Syn.shift (Syn.shift x)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have e := (right_map_cell (weightedAdjoint w A' b' N' x') A' N' b' N' (var 1) (var 0) hi hj).eqTrans
    (rectangular_product_lookup (weightedAdjoint w A' b' N' x') A' b' N' (var 1) (var 0) hi hj).eqSymm
  simpa only [Δ, N', b', A', x', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_rightMap, subst_rectangularProduct, subst_weightedAdjoint, weightedGram] using
    (LeanProofs.IPRA.Analysis.GaussianRationalValueEquality.value_equal_of_code e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram
