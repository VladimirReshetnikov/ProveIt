import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowTransport

/-!
# Equal rows force the actual Gaussian scalar determinant to vanish

An involutive numerical row selector moves one of the repeated rows to the
last position. The checked repeated-last-row theorem gives a vanishing
determinant. Applying the same selector again restores the field values of
the original scalar cells.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRepeatedRows

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr subst_scalarDet)
open GaussianScalarDeterminantRowSelection (selected selected_lookup selected_determinant_zero)
open GaussianScalarDeterminantLastRowTransport (repeatedLastRow repeated_last_determinant normalized_read_value)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq recode_canonical)
open GaussianRationalValueEquality (valueEqual value_equal_symm value_equal_trans)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The transposition of row indices i and j. -/
def swapIndex (i j r : PTm n) : PTm n :=
  sel (eqb r i) j (sel (eqb r j) i r)

ipra_subst swapIndex [sel]

private theorem swap_index_congr {i j r s : PTm n} (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] swapIndex i j r ≐ swapIndex i j s := by
  ipra_congr (swapIndex (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl i, .eqRefl j, h]

private theorem swap_index_left (i j : PTm n) : Γ ⊢[PRAAx] swapIndex i j i ≐ j :=
  sel_one (eqb_of_eq (.eqRefl _))

private theorem swap_index_right (i j : PTm n) : Γ ⊢[PRAAx] swapIndex i j j ≐ i := by
  refine .orE (eq_or_ne j i) ?_ ?_
  · exact (sel_one (eqb_of_eq Prf.hyp0)).eqTrans Prf.hyp0
  · exact (sel_zero (eqb_of_ne Prf.hyp0)).eqTrans (sel_one (eqb_of_eq (.eqRefl _)))

private theorem swap_index_other {i j r : PTm n}
    (hi : Γ ⊢[PRAAx] neg (r ≐ i)) (hj : Γ ⊢[PRAAx] neg (r ≐ j)) :
    Γ ⊢[PRAAx] swapIndex i j r ≐ r :=
  (sel_zero (eqb_of_ne hi)).eqTrans (sel_zero (eqb_of_ne hj))

/-- Applying the concrete selector twice gives back every original index. -/
theorem swap_index_involutive (i j r : PTm n) :
    Γ ⊢[PRAAx] swapIndex i j (swapIndex i j r) ≐ r := by
  refine .orE (eq_or_ne r i) ?_ ?_
  · let Δ := (r ≐ i) :: Γ
    have h : Δ ⊢[PRAAx] r ≐ i := Prf.hyp0
    have e := (swap_index_congr (i := i) (j := j) h).eqTrans (swap_index_left i j)
    exact (swap_index_congr e).eqTrans ((swap_index_right i j).eqTrans h.eqSymm)
  · refine .orE (eq_or_ne r j) ?_ ?_
    · let Δ := (r ≐ j) :: neg (r ≐ i) :: Γ
      have h : Δ ⊢[PRAAx] r ≐ j := Prf.hyp0
      have e := (swap_index_congr (i := i) (j := j) h).eqTrans (swap_index_right i j)
      exact (swap_index_congr e).eqTrans ((swap_index_left i j).eqTrans h.eqSymm)
    · have e := swap_index_other (Γ := neg (r ≐ j) :: neg (r ≐ i) :: Γ)
        (i := i) (j := j) (r := r) Prf.hyp1 Prf.hyp0
      exact (swap_index_congr e).eqTrans e

private theorem swap_index_bound {m i j r : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (swapIndex i j r) m := by
  refine .orE (eq_or_ne r i) ?_ ?_
  · exact lt_congr ((swap_index_congr Prf.hyp0).eqTrans (swap_index_left i j)).eqSymm
      (.eqRefl _) hj.wk
  · refine .orE (eq_or_ne r j) ?_ ?_
    · exact lt_congr ((swap_index_congr Prf.hyp0).eqTrans (swap_index_right i j)).eqSymm
        (.eqRefl _) hi.wk.wk
    · exact lt_congr (swap_index_other Prf.hyp1 Prf.hyp0).eqSymm (.eqRefl _) hr.wk.wk

private def swapBody : PTm 2 := swapIndex (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The actual table obtained by the determinant library's row selector. -/
def swapTable (A m i j : PTm n) : PTm n := selected swapBody A m (pairT i j)

ipra_subst swapTable

private theorem swap_body_at (i j r : PTm n) :
    Γ ⊢[PRAAx] inst2 swapBody r (pairT i j) ≐ swapIndex i j r := by
  simp only [swapBody, inst2, subst_swapIndex, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (swapIndex (var 0) (var 1) (var 2) : PTm 3) with [fst_pair i j, snd_pair i j, .eqRefl r]

private theorem swap_cell (A m i j r c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hr : Γ ⊢[PRAAx] lt r m)
    (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell (swapTable A m i j) r c ≐ recode (cell A (swapIndex i j r) c) := by
  have idx := swap_body_at (Γ := Γ) i j r
  have bound := lt_congr idx.eqSymm (.eqRefl _) (swap_index_bound hi hj hr)
  exact (selected_lookup swapBody A m (pairT i j) r c hr hc bound).eqTrans
    (recode_congr (cell_congr (.eqRefl _) idx (.eqRefl _)))

private theorem swap_twice_cell (A m i j r c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hr : Γ ⊢[PRAAx] lt r m)
    (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] valueEqual (cell (swapTable (swapTable A m i j) m i j) r c) (cell A r c) := by
  let k := swapIndex i j r
  have first := swap_cell (swapTable A m i j) m i j r c hi hj hr hc
  have second := swap_cell A m i j k c hi hj (swap_index_bound hi hj hr) hc
  have back := recode_congr (cell_congr (.eqRefl A) (swap_index_involutive (Γ := Γ) i j r) (.eqRefl c))
  have e := first.eqTrans (recode_congr (second.eqTrans back))
  exact normalized_read_value (e.eqTrans (recode_eq _ (recode_canonical _)))

/-- A zero determinant of the row-swapped table gives zero for the original table. -/
theorem swap_determinant_zero_reflect (A m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] scalarDet (swapTable A m i j) m ≐ qzero) :
    Γ ⊢[PRAAx] scalarDet A m ≐ qzero := by
  have cells : Γ ⊢[PRAAx] scalarCellsEqual (swapTable (swapTable A m i j) m i j) A m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let a := Syn.shift (Syn.shift A)
    let b := Syn.shift (Syn.shift m)
    let p := Syn.shift (Syn.shift i)
    let q := Syn.shift (Syn.shift j)
    let Δ := lt (var 0) b :: List.map Fm.shift (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)
    have rp : Δ ⊢[PRAAx] lt p b := (Order.shift_lt (Order.shift_lt hi)).wk.wk
    have rq : Δ ⊢[PRAAx] lt q b := (Order.shift_lt (Order.shift_lt hj)).wk.wk
    have rr : Δ ⊢[PRAAx] lt (var 1) b :=
      (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
    have cc : Δ ⊢[PRAAx] lt (var 0) b := Prf.hyp0
    simpa only [Δ, a, b, p, q, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_swapTable, subst_cell] using
      swap_twice_cell a b p q (var 1) (var 0) rp rq rr cc
  exact (scalar_det_congr _ _ _ cells).eqSymm.eqTrans
    (selected_determinant_zero swapBody (swapTable A m i j) m (pairT i j) h)

/-- Two rows agree on the native Gaussian rational value of every bounded
column. -/
def equalRows (A m i j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    valueEqual (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift A) (Syn.shift j) (var 0)))

ipra_subst equalRows [Syn.subst_shift, Syn.shift_subst]

/-- Read the bounded field equality for one column. -/
theorem equal_rows_at (A m i j c : PTm n) (h : Γ ⊢[PRAAx] equalRows A m i j)
    (hc : Γ ⊢[PRAAx] lt c m) : Γ ⊢[PRAAx] valueEqual (cell A i c) (cell A j c) := by
  have rule : Γ ⊢[PRAAx] lt c m ⟶ valueEqual (cell A i c) (cell A j c) := by
    simpa [equalRows] using h.allE c
  exact .impE rule hc


theorem equal_rows_symm {A m i j : PTm n} (h : Γ ⊢[PRAAx] equalRows A m i j) :
    Γ ⊢[PRAAx] equalRows A m j i := by
  refine .allI (.impI ?_)
  exact value_equal_symm _ _ (Prf.impE h.allOpen.wk Prf.hyp0)

private theorem equal_rows_resize {A m d i j : PTm n}
    (dim : Γ ⊢[PRAAx] m ≐ d) (h : Γ ⊢[PRAAx] equalRows A m i j) :
    Γ ⊢[PRAAx] equalRows A d i j := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have read : Δ ⊢[PRAAx] equalRows (Syn.shift A) (Syn.shift m) (Syn.shift i) (Syn.shift j) := by
    simpa only [Fm.shift, Syn.shift, subst_equalRows] using h.shift.wk
  exact equal_rows_at _ _ _ _ _ read (lt_congr (.eqRefl _) (Order.shift_eq dim).wk.eqSymm Prf.hyp0)

private theorem swapped_last_repeats (A last i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (succ last))
    (h : Γ ⊢[PRAAx] equalRows A (succ last) i j) :
    Γ ⊢[PRAAx] repeatedLastRow (swapTable A (succ last) j last) last i := by
  refine .allI (.impI ?_)
  let a := Syn.shift A
  let l := Syn.shift last
  let r := Syn.shift i
  let s := Syn.shift j
  let c : PTm (n + 1) := var 0
  let Δ := lt c (succ l) :: Γ.map Fm.shift
  have rr : Δ ⊢[PRAAx] lt r s := (Order.shift_lt hi).wk
  have ss : Δ ⊢[PRAAx] lt s (succ l) := by
    simpa only [Δ, s, l, Syn.shift, PTm.subst_succ] using (Order.shift_lt hj).wk
  have ll : Δ ⊢[PRAAx] lt l (succ l) := le_refl _
  have cc : Δ ⊢[PRAAx] lt c (succ l) := Prf.hyp0
  have rl : Δ ⊢[PRAAx] lt r l := lt_of_lt_of_le rr ((succ_monus_succ _ _).eqSymm.eqTrans ss)
  have read : Δ ⊢[PRAAx] equalRows a (succ l) r s := by
    simpa only [a, l, r, s, Fm.shift, Syn.shift, PTm.subst_succ, subst_equalRows] using h.shift.wk
  have swappedLast := normalized_read_value
    ((swap_cell a (succ l) s l l c ss ll ll cc).eqTrans
      (recode_congr (cell_congr (.eqRefl _) (swap_index_right s l) (.eqRefl _))))
  have swappedEarly := normalized_read_value
    ((swap_cell a (succ l) s l r c ss ll (lt_of_lt_of_le rr (le_of_lt ss)) cc).eqTrans
      (recode_congr (cell_congr (.eqRefl _) (swap_index_other (Common.ne_of_lt rr) (Common.ne_of_lt rl)) (.eqRefl _))))
  have original := equal_rows_at a (succ l) r s c read cc
  have e := value_equal_trans _ _ _ swappedLast
    (value_equal_trans _ _ _ (value_equal_symm _ _ original) (value_equal_symm _ _ swappedEarly))
  simpa only [Δ, a, l, r, s, c, Syn.shift, PTm.subst_succ, subst_swapTable] using e

/-- If an earlier row agrees with a later row, the scalar determinant vanishes. -/
theorem scalar_det_zero_of_ordered_equal_rows (A m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] equalRows A m i j) :
    Γ ⊢[PRAAx] scalarDet A m ≐ qzero := by
  let l := pred m
  have dim : Γ ⊢[PRAAx] m ≐ succ l := Common.pos_of_one_le (le_trans (zero_lt_succ j) hj)
  have js := lt_congr (.eqRefl _) dim hj
  have hs := equal_rows_resize dim h
  have il : Γ ⊢[PRAAx] lt i l := lt_of_lt_of_le hi ((succ_monus_succ j l).eqSymm.eqTrans js)
  have duplicated := swapped_last_repeats A l i j hi js hs
  have vanish := repeated_last_determinant (swapTable A (succ l) j l) l i il duplicated
  have cong : Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet A (succ l) := by
    ipra_congr (scalarDet (var 0) (var 1) : PTm 2) with [.eqRefl A, dim]
  exact cong.eqTrans (swap_determinant_zero_reflect _ _ _ _ js (le_refl _) vanish)

/-- A repeated pair of distinct rows in a bounded Gaussian scalar square
table forces the actual runtime determinant to vanish. -/
theorem scalar_det_zero_of_equal_rows (A m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (different : Γ ⊢[PRAAx] neg (i ≐ j))
    (h : Γ ⊢[PRAAx] equalRows A m i j) : Γ ⊢[PRAAx] scalarDet A m ≐ qzero :=
  .orE (Order.lt_or_gt_of_ne different)
    (scalar_det_zero_of_ordered_equal_rows A m i j Prf.hyp0 hj.wk h.wk)
    (scalar_det_zero_of_ordered_equal_rows A m j i Prf.hyp0 hi.wk (equal_rows_symm h.wk))

/-- The bounded equal-row rule as a closed iPRA theorem in the actual table code. -/
theorem actual_repeated_rows_determinant_zero_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (lt (var 2) (var 1) ⟶ lt (var 3) (var 1) ⟶ neg (var 2 ≐ var 3) ⟶
      equalRows (var 0) (var 1) (var 2) (var 3) ⟶ scalarDet (var 0) (var 1) ≐ qzero) :=
  closeUniv 4 (.impI (.impI (.impI (.impI
    (scalar_det_zero_of_equal_rows _ _ _ _ hyp2.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRepeatedRows
