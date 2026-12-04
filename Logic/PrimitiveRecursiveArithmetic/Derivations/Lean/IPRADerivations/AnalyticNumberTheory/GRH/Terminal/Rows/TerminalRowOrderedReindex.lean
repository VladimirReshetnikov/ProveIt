import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowFiberGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSignedFiber
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-!
# Reindex the rectangular determinant expansion onto the subset grid

Repeated choices have a zero left minor. The remaining original terms
move to the unique increasing subset and retained permutation, with
zero extension on both sides of the partial reindex.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowOrderedReindex

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq recode_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantTranspose (scalar_det_transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields scalar_fields_at subst_scalarFields)
open LeanProofs.IPRA.Analysis.GaussianScalarRectangularDeterminant
  (selectedColumns selected_columns_lookup subst_selectedColumns orderedBody orderedData subst_orderedData ordered_body_at orderedSum)
open LeanProofs.IPRA.Analysis.GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one subst_select)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (dg_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count distinct)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor row_minor_at subst_rowMinor distinct_of_minor_nonzero)
open TerminalRowFiberWords (permutedWord permuted_word_bound)
open TerminalRowIncreasing (increasingWordBit subst_increasingWordBit increasing_rows_bit_cases)
open TerminalRowFiberGrid (gridBound subst_gridBound gridChoice subst_gridChoice gridOwner subst_gridOwner
  gridSubset subst_gridSubset gridOrdinal subst_gridOrdinal grid_choice_kept grid_choice_skipped grid_owner_bound
  grid_cross_at distinct_word_cases distinct_word_zero distinct_word_one)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transpose_of_selected_values (A b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarCellsEqual (transpose (selectedColumns A b N u) N N)
      (rowMinor (transpose A N b) (digitRows b N u) N) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let b' := Syn.shift (Syn.shift b)
  let N' := Syn.shift (Syn.shift N)
  let u' := Syn.shift (Syn.shift u)
  let i : PTm (n + 1 + 1) := var 1
  let j : PTm (n + 1 + 1) := var 0
  let Δ := lt j N' :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have label := digit_rows_at b' u' hi
  have bound := dg_lt (Common.pos_of_one_le pos) i u'
  have left := (transpose_lookup (selectedColumns A' b' N' u') N' N' i j hi hj).eqTrans
    (selected_columns_lookup A' b' N' u' j i hj hi)
  have right := (row_minor_at (transpose A' N' b') (digitRows b' N' u') hi hj).eqTrans
    (recode_congr ((cell_congr (.eqRefl _) label (.eqRefl j)).eqTrans
      (transpose_lookup A' N' b' (coef b' u' i) j bound hj)))
  have eq := (recode_congr left).eqTrans
    (((recode_congr right).eqTrans (recode_eq _ (recode_canonical _))).eqSymm)
  simpa only [Δ, A', b', N', u', i, j, Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.succ_zero_eq_one,
    subst_selectedColumns, subst_transpose, subst_rowMinor, subst_digitRows] using equal_values_of_recode_equal _ _ eq

/-- Nonzero determinant of the chosen columns proves that the actual choice digits are distinct. -/
theorem selected_columns_distinct_of_nonzero (A b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] neg (scalarDet (selectedColumns A b N u) N ≐ qzero)) :
    Γ ⊢[PRAAx] distinct (digitRows b N u) N := by
  let L := selectedColumns A b N u
  have det := (scalar_det_transpose L N).eqSymm.eqTrans
    (scalar_det_congr _ _ _ (transpose_of_selected_values A b N u hb))
  exact distinct_of_minor_nonzero _ _ _ (.impI (.impE h.wk (det.wk.eqTrans Prf.hyp0)))

/-- Repeated choice digits force the entire literal ordered summand to vanish. -/
theorem ordered_term_zero_of_repeated (A B b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] neg (distinct (digitRows b N u) N)) :
    Γ ⊢[PRAAx] inst2 orderedBody u (orderedData A B b N) ≐ qzero := by
  have left : Γ ⊢[PRAAx] scalarDet (selectedColumns A b N u) N ≐ qzero :=
    .orE (eq_or_ne _ _) Prf.hyp0 (.botE _ (.impE h.wk
      (selected_columns_distinct_of_nonzero A b N u hb.wk Prf.hyp0)))
  exact (ordered_body_at A B b N u).eqTrans ((qmul_congr left (.eqRefl _)).eqTrans (qmul_zero_left _))

private def gridChoiceBody : PTm 2 := gridChoice (scalarFields (var 1) 3) (scalarFields (var 1) 2) (var 0)
private def gridOwnerBody : PTm 2 := gridOwner (scalarFields (var 1) 3) (scalarFields (var 1) 2) (var 0)

private theorem grid_choice_body_at (A B b N v : PTm n) :
    Γ ⊢[PRAAx] inst2 gridChoiceBody v (orderedData A B b N) ≐ gridChoice b N v := by
  simp only [gridChoiceBody, inst2, subst_gridChoice, subst_scalarFields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [orderedData]
  ipra_congr (gridChoice (var 0) (var 1) (var 2) : PTm 3)
    with [scalar_fields_at A B N b 3, scalar_fields_at A B N b 2, .eqRefl v] using [subst_gridChoice]

private theorem grid_owner_body_at (A B b N u : PTm n) :
    Γ ⊢[PRAAx] inst2 gridOwnerBody u (orderedData A B b N) ≐ gridOwner b N u := by
  simp only [gridOwnerBody, inst2, subst_gridOwner, subst_scalarFields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [orderedData]
  ipra_congr (gridOwner (var 0) (var 1) (var 2) : PTm 3)
    with [scalar_fields_at A B N b 3, scalar_fields_at A B N b 2, .eqRefl u] using [subst_gridOwner]

private def weightedGridTerm (b N v x : PTm n) : PTm n :=
  select (increasingWordBit b N (gridSubset N v)) qzero (inst2 orderedBody (gridChoice b N v) x)

ipra_subst weightedGridTerm [subst_select, subst_increasingWordBit, subst_gridSubset, subst_qzero, subst_inst2,
  subst_gridChoice]

/-- Read a grid position in the original ordered expansion, or zero if the subset fails the increasing test. -/
def weightedGridBody : PTm 2 :=
  weightedGridTerm (scalarFields (var 1) 3) (scalarFields (var 1) 2) (var 0) (var 1)

private theorem weighted_grid_at (A B b N v : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedGridBody v (orderedData A B b N) ≐ weightedGridTerm b N v (orderedData A B b N) := by
  simp only [weightedGridBody, inst2, subst_weightedGridTerm, subst_scalarFields, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [orderedData]
  ipra_congr (weightedGridTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [scalar_fields_at A B N b 3, scalar_fields_at A B N b 2, .eqRefl v, .eqRefl _] using [subst_weightedGridTerm]

theorem weighted_grid_kept (A B b N v : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ one) :
    Γ ⊢[PRAAx] inst2 weightedGridBody v (orderedData A B b N) ≐
      inst2 orderedBody (gridChoice b N v) (orderedData A B b N) :=
  (weighted_grid_at A B b N v).eqTrans (select_one _ _ _ h)

theorem weighted_grid_skipped (A B b N v : PTm n)
    (h : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ zero) :
    Γ ⊢[PRAAx] inst2 weightedGridBody v (orderedData A B b N) ≐ qzero :=
  (weighted_grid_at A B b N v).eqTrans (select_zero _ _ _ h)

private theorem bodies_cross_at (A B b N v u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] lt v (gridBound b N)) (hu : Γ ⊢[PRAAx] lt u (pw b N)) :
    Γ ⊢[PRAAx] Fm.iff (inst2 gridChoiceBody v (orderedData A B b N) ≐ u)
      (inst2 gridOwnerBody u (orderedData A B b N) ≐ v) := by
  have p := grid_choice_body_at (Γ := Γ) A B b N v
  have q := grid_owner_body_at (Γ := Γ) A B b N u
  have eq := grid_cross_at b N v u hb hv hu
  exact .andI (.impI (q.wk.eqTrans (eq.wk.iffMp (p.wk.eqSymm.eqTrans Prf.hyp0))))
    (.impI (p.wk.eqTrans (eq.wk.iffMpr (q.wk.eqSymm.eqTrans Prf.hyp0))))

private theorem grid_row_outside (A B b N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (pw b N) (inst2 gridChoiceBody v (orderedData A B b N))) :
    Γ ⊢[PRAAx] recode (inst2 weightedGridBody v (orderedData A B b N)) ≐ qzero := by
  refine .orE (increasing_rows_bit_cases (digitRows b N (gridSubset N v)) N) ?_ ?_
  · exact (recode_congr (weighted_grid_skipped A B b N v Prf.hyp0)).eqTrans (recode_eq _ qzero_canonical)
  · have inside := lt_congr
      ((grid_choice_body_at A B b N v).eqTrans (grid_choice_kept b N v Prf.hyp0)).eqSymm (.eqRefl _)
      (permuted_word_bound b N (gridSubset N v) (wordCode N (gridOrdinal N v)) hb.wk)
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le inside h.wk))

private theorem grid_column_inside (A B b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] lt u (pw b N)) (hv : Γ ⊢[PRAAx] lt (inst2 gridOwnerBody u (orderedData A B b N)) (gridBound b N)) :
    Γ ⊢[PRAAx] recode (inst2 weightedGridBody (inst2 gridOwnerBody u (orderedData A B b N)) (orderedData A B b N)) ≐
      recode (inst2 orderedBody u (orderedData A B b N)) := by
  let v := inst2 gridOwnerBody u (orderedData A B b N)
  have image := (grid_cross_at b N v u hb hv hu).iffMpr (grid_owner_body_at A B b N u).eqSymm
  refine .orE (increasing_rows_bit_cases (digitRows b N (gridSubset N v)) N) ?_ ?_
  · exact .botE _ (lt_irrefl _ _ (lt_congr
      (image.wk.eqSymm.eqTrans (grid_choice_skipped b N v Prf.hyp0)) (.eqRefl _) hu.wk))
  · exact recode_congr ((weighted_grid_kept A B b N v Prf.hyp0).eqTrans
      (congrInst2 orderedBody image.wk (.eqRefl _)))

private theorem grid_column_outside (A B b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le (gridBound b N) (inst2 gridOwnerBody u (orderedData A B b N))) :
    Γ ⊢[PRAAx] recode (inst2 orderedBody u (orderedData A B b N)) ≐ qzero := by
  refine .orE (distinct_word_cases b N u) ?_ ?_
  · exact (recode_congr (ordered_term_zero_of_repeated A B b N u hb.wk
      ((distinct_word_zero b N u).iffMp Prf.hyp0))).eqTrans (recode_eq _ qzero_canonical)
  · have inside := lt_congr (grid_owner_body_at A B b N u).eqSymm (.eqRefl _)
      (grid_owner_bound b N u hb.wk ((distinct_word_one b N u).iffMp Prf.hyp0))
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le inside h.wk))

/-- Reindex the original ordered determinant sum to the padded subset–permutation grid. -/
theorem ordered_sum_eq_grid (A B b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] orderedSum A B b N ≐
      LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum weightedGridBody (gridBound b N) (orderedData A B b N) := by
  let x := orderedData A B b N
  have cross : Γ ⊢[PRAAx] crossed gridChoiceBody gridOwnerBody (gridBound b N) (pw b N) x := by
    refine .allI (.impI (.allI (.impI ?_)))
    let A' := Syn.shift (Syn.shift A)
    let B' := Syn.shift (Syn.shift B)
    let b' := Syn.shift (Syn.shift b)
    let N' := Syn.shift (Syn.shift N)
    let v : PTm (n + 1 + 1) := var 1
    let u : PTm (n + 1 + 1) := var 0
    let Δ := lt u (pw b' N') :: (lt (var 0) (Syn.shift (gridBound b N)) :: Γ.map Fm.shift).map Fm.shift
    have hv : Δ ⊢[PRAAx] lt v (gridBound b' N') := by
      simpa only [Δ, b', N', v, Syn.shift, subst_gridBound, Syn.subst_var, Fin.succ_zero_eq_one] using
        (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift (gridBound b N)) Prf.hyp0).wk
    have hu : Δ ⊢[PRAAx] lt u (pw b' N') := Prf.hyp0
    have pos : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
    simpa only [Δ, A', B', b', N', x, v, u, Syn.shift, subst_orderedData, subst_gridBound, pw, subst_ap2,
      Syn.subst_subst, Syn.subst_var, Fin.succ_zero_eq_one] using bodies_cross_at A' B' b' N' v u pos hv hu
  have rows : Γ ⊢[PRAAx] rowSupport weightedGridBody gridChoiceBody (gridBound b N) (pw b N) x := by
    refine .allI (.impI (.impI ?_))
    simp only [Syn.shift, x, subst_gridBound, subst_orderedData, pw, subst_ap2]
    exact grid_row_outside (Syn.shift A) (Syn.shift B) (Syn.shift b) (Syn.shift N) (var 0)
      (Order.shift_one_le hb).wk.wk Prf.hyp0
  have cols : Γ ⊢[PRAAx] columnSupport weightedGridBody orderedBody gridOwnerBody (gridBound b N) (pw b N) x := by
    refine .allI (.impI (.andI (.impI ?_) (.impI ?_)))
    · simp only [Syn.shift, x, subst_gridBound, subst_orderedData, pw, subst_ap2]
      exact grid_column_inside (Syn.shift A) (Syn.shift B) (Syn.shift b) (Syn.shift N) (var 0)
        (Order.shift_one_le hb).wk.wk Prf.hyp1 Prf.hyp0
    · simp only [Syn.shift, x, subst_gridBound, subst_orderedData]
      exact grid_column_outside (Syn.shift A) (Syn.shift B) (Syn.shift b) (Syn.shift N) (var 0)
        (Order.shift_one_le hb).wk.wk Prf.hyp0
  exact (partial_reindex_sum weightedGridBody orderedBody gridChoiceBody gridOwnerBody (gridBound b N)
    (pw b N) x cross rows cols).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowOrderedReindex
