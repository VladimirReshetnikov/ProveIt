import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-!
# Remove the weights from a selected minor of the weighted adjoint

For the same word used by the rectangular expansion, the weighted minor
is the product of the selected row weights times the conjugate of the
determinant of the transposed row minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (selectedColumns subst_selectedColumns selected_columns_lookup)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantConjugation
  (conjugateCells determinant_conjugate)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantColumnScaling
  (weightedColumns determinant_scale_columns)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point point_congr point_canonical point_represents subst_point)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul canonical_unique)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale
  (naturalPoint subst_naturalPoint natural_point_one natural_point_mul)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open TerminalRowOrdering (rowProduct subst_rowProduct row_product_zero row_product_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at)
open TerminalRowWeightedGram (weightedAdjoint subst_weightedAdjoint weighted_adjoint_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def conjugateBody : PTm 3 := point (cell (var 2) (var 0) (var 1))
private def conjugateTable (A N : PTm n) : PTm n := table conjugateBody N N A

ipra_subst conjugateTable [subst_table]

private theorem conjugate_at (A N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (conjugateTable A N) i j ≐ point (cell A i j) := by
  simpa [conjugateTable, conjugateBody, subst_cell] using table_lookup conjugateBody N N A i j hi hj

/-- The original natural weight of the row at a selected position, as a Gaussian point.
The data consists of the selected row sequence and the original weight parameter. -/
def selectedWeightBody (w : PTm 2) : PTm 2 :=
  naturalPoint (inst2 w (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

theorem selected_weight_at (w : PTm 2) (P x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectedWeightBody w) j (pairT P x) ≐ naturalPoint (inst2 w (entry P j) x) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT P x] (selectedWeightBody w) ≐ _
  simp only [selectedWeightBody, subst_naturalPoint, subst_inst2, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (naturalPoint (inst2 w (entry (var 0) (var 1)) (var 2)) : PTm 3)
    with [fst_pair P x, .eqRefl j, snd_pair P x] using [subst_naturalPoint, subst_inst2, subst_entry]

private def weightFoldLaw (w : PTm 2) (P N x : PTm n) : Fm PTm n :=
  qprod (selectedWeightBody w) N (pairT P x) ≐ naturalPoint (rowProduct w P N x)

ipra_subst weightFoldLaw [subst_qprod, subst_pairT, subst_naturalPoint, subst_rowProduct]

private theorem weight_fold_step (w : PTm 2) (P N x : PTm n) (h : Γ ⊢[PRAAx] weightFoldLaw w P N x) :
    Γ ⊢[PRAAx] weightFoldLaw w P (succ N) x := by
  refine (product_succ _ _ _).eqTrans ((qmul_congr h (selected_weight_at w P x N)).eqTrans
    ((natural_point_mul _ _).eqTrans ?_))
  ipra_congr (naturalPoint (var 0) : PTm 1) with [(row_product_succ w P N x).eqSymm] using [subst_naturalPoint]

/-- The field-valued factor is the natural product used in the support bound. -/
theorem weight_fold (w : PTm 2) (P N x : PTm n) :
    Γ ⊢[PRAAx] qprod (selectedWeightBody w) N (pairT P x) ≐ naturalPoint (rowProduct w P N x) := by
  have all : Γ ⊢[PRAAx] .all (weightFoldLaw w (Syn.shift P) (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_weightFoldLaw]
    · refine (product_zero _ _).eqTrans (natural_point_one.eqSymm.eqTrans ?_)
      ipra_congr (naturalPoint (var 0) : PTm 1) with [(row_product_zero w P x).eqSymm] using [subst_naturalPoint]
    · exact weight_fold_step w _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] weightFoldLaw w P N x
  simpa only [subst_weightFoldLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

private theorem point_recode (q : PTm n) : Γ ⊢[PRAAx] point (recode q) ≐ point q :=
  canonical_unique _ _ _ _ (point_canonical _) (point_canonical _) (raw_den_positive q)
    (point_represents _ _ (rawDen q) (raw_den_positive q) (recode_represents q))
    (point_represents _ _ (rawDen q) (raw_den_positive q) (raw_represents q))

private theorem transposed_minor_at (A P N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (transpose (rowMinor A P N) N N) i j ≐ recode (cell A (entry P j) i) :=
  (transpose_lookup (rowMinor A P N) N N i j hi hj).eqTrans (row_minor_at A P hj hi)

private theorem selected_adjoint_at (w : PTm 2) (A b N u x i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (selectedColumns (weightedAdjoint w A b N x) b N u) i j ≐
      qmul (inst2 (selectedWeightBody w) j (pairT (digitRows b N u) x))
        (cell (conjugateTable (transpose (rowMinor A (digitRows b N u) N) N N) N) i j) := by
  let d := Foundations.RuntimePermutationWords.digit b u j
  let P := digitRows b N u
  have db : Γ ⊢[PRAAx] lt d b := dg_lt (Common.pos_of_one_le hb) j u
  have row : Γ ⊢[PRAAx] entry P j ≐ d := digit_rows_at b u hj
  have scale : Γ ⊢[PRAAx] inst2 (selectedWeightBody w) j (pairT P x) ≐ naturalPoint (inst2 w d x) :=
    (selected_weight_at w P x j).eqTrans (by
      ipra_congr (naturalPoint (inst2 w (var 0) (var 1)) : PTm 2)
        with [row, .eqRefl x] using [subst_naturalPoint, subst_inst2])
  have read : Γ ⊢[PRAAx] cell (conjugateTable (transpose (rowMinor A P N) N N) N) i j ≐ point (cell A d i) :=
    (conjugate_at _ _ i j hi hj).eqTrans
      ((point_congr ((transposed_minor_at A P N i j hi hj).eqTrans
        (recode_congr (cell_congr (.eqRefl A) row (.eqRefl i))))).eqTrans (point_recode _))
  exact (selected_columns_lookup (weightedAdjoint w A b N x) b N u i j hi hj).eqTrans
    ((weighted_adjoint_at w A b N x hi db).eqTrans (qmul_congr scale read).eqSymm)

/-- An actual minor of the weighted adjoint splits into its row weights and an unweighted conjugate. -/
theorem weighted_selected_minor (w : PTm 2) (A b N u x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns (weightedAdjoint w A b N x) b N u) N ≐
      qmul (qprod (selectedWeightBody w) N (pairT (digitRows b N u) x))
        (point (scalarDet (transpose (rowMinor A (digitRows b N u) N) N N) N)) := by
  let P := digitRows b N u
  let T := transpose (rowMinor A P N) N N
  let C := conjugateTable T N
  let B := selectedColumns (weightedAdjoint w A b N x) b N u
  let N' := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have weights : Γ ⊢[PRAAx] weightedColumns (selectedWeightBody w) C B N (pairT P x) := by
    refine .allI (.impI (.allI (.impI ?_)))
    have e := selected_adjoint_at (Γ := Δ) w (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift b))
      N' (Syn.shift (Syn.shift u)) (Syn.shift (Syn.shift x)) (var 1) (var 0)
      (Order.shift_one_le (Order.shift_one_le hb)).wk.wk hi hj
    simpa only [Δ, P, T, C, B, N', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_selectedColumns,
      subst_weightedAdjoint, subst_conjugateTable, subst_transpose, subst_rowMinor, subst_digitRows, subst_pairT] using e
  have conj : Γ ⊢[PRAAx] conjugateCells T C N := by
    refine .allI (.impI (.allI (.impI ?_)))
    have e := conjugate_at (Γ := Δ) (Syn.shift (Syn.shift T)) N' (var 1) (var 0) hi hj
    simpa only [Δ, C, N', Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_conjugateTable] using e
  exact (determinant_scale_columns _ _ _ _ _ weights).eqTrans
    (qmul_congr (.eqRefl _) (determinant_conjugate T C N conj).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedMinor
