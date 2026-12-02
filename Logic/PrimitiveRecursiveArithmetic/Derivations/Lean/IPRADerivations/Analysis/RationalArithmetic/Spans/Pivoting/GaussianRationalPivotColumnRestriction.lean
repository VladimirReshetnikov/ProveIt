import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalRowElimination
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalPivotHistoryCount

/-!
# Restriction to marked Gaussian pivot columns

Retain the marked columns of a rectangular table. Spread a vector on
those columns to the full width by inserting zeros at unmarked columns.
The actual filtered sum proves that these operations preserve each row
dot product.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalPivotColumnRestriction

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalBlockSums
  (selectedBody filteredData selected_body_at subst_filteredData maskBody mask_zero mask_kept filtered_sum)
open GaussianRationalFiberVandermonde (table subst_table table_lookup table_length table_row_length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero)
open GaussianRationalPivotHistoryCount (markedBit subst_markedBit markedBody marked_body_at
  marked_cases marked_zero marked_one count)
open GaussianRationalRowElimination (shape rowDot dotData subst_dotData dotBody dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel sel_congr)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev retainedCount (H N : PTm n) : PTm n := Foundations.FilteredEnumeration.rank markedBody N H
abbrev retainedColumn (H N j : PTm n) : PTm n := sel markedBody j N H

theorem retained_count (H N : PTm n) : Γ ⊢[PRAAx] retainedCount H N ≐ count H N := by
  unfold retainedCount count Foundations.FilteredEnumeration.rank
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [Foundations.BoundedReflection.inst2_sgB, marked_body_at]
  let z := markedBit (Syn.shift H) (var 0)
  refine .orE (marked_cases (Syn.shift H) (var 0)) ?_ ?_
  · have off : (z ≐ zero) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] z ≐ zero := Prf.hyp0
    exact ((Common.congrSg off).eqTrans sg_zero).eqTrans off.eqSymm
  · have on : (z ≐ one) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] z ≐ one := Prf.hyp0
    exact ((Common.congrSg on).eqTrans (sg_succ zero)).eqTrans on.eqSymm

theorem retained_column_marked (H N j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount H N)) :
    Γ ⊢[PRAAx] neg (entry H (retainedColumn H N j) ≐ zero) := by
  have kept := (sel_spec markedBody hj).andE₂.andE₁
  rw [marked_body_at] at kept
  exact .impI (.impE kept.wk (marked_zero _ _ Prf.hyp0))

private def restrictedBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (retainedColumn (sndT (sndT (var 2))) (fstT (sndT (var 2))) (var 1))

/-- The original rows with only the columns marked by the supplied history. -/
def restrictColumns (A M N H : PTm n) : PTm n :=
  table restrictedBody M (retainedCount H N) (pairT A (pairT N H))

ipra_subst restrictColumns [subst_table, subst_pairT, subst_ap2]

theorem restricted_shape (A M N H : PTm n) :
    Γ ⊢[PRAAx] shape (restrictColumns A M N H) M (retainedCount H N) := by
  refine .andI (table_length _ _ _ _) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  simpa only [Δ, Syn.shift, subst_ap2, subst_pairT, subst_table, restrictColumns, retainedCount,
    Foundations.FilteredEnumeration.rank] using
    table_row_length (Γ := Δ) restrictedBody (Syn.shift M) (retainedCount (Syn.shift H) (Syn.shift N))
      (pairT (Syn.shift A) (pairT (Syn.shift N) (Syn.shift H))) (var 0) Prf.hyp0

theorem restricted_lookup (A M N H i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j (retainedCount H N)) :
    Γ ⊢[PRAAx] cell (restrictColumns A M N H) i j ≐ cell A i (retainedColumn H N j) := by
  refine (table_lookup restrictedBody M (retainedCount H N) (pairT A (pairT N H)) i j hi hj).eqTrans ?_
  simp only [restrictedBody, subst_cell, subst_sel, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have d := snd_pair (Γ := Γ) A (pairT N H)
  simpa only [cell] using entry_congr (entry_congr (fst_pair A (pairT N H)) (.eqRefl i))
    (sel_congr markedBody (.eqRefl j) d.fstE d.sndE)

private def scatterBody : PTm 2 :=
  RationalArithmetic.select (markedBit (fstT (var 1)) (var 0)) qzero
    (entry (sndT (var 1)) (retainedCount (fstT (var 1)) (var 0)))

/-- Lift a filtered vector to the original width, giving every unmarked column value zero. -/
def scatter (H N C : PTm n) : PTm n := sequence scatterBody N (pairT H C)

ipra_subst scatter [subst_sequence, subst_pairT]

private theorem scatter_at (H N C j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (scatter H N C) j ≐
      RationalArithmetic.select (markedBit H j) qzero (entry C (retainedCount H j)) := by
  refine (sequence_decode scatterBody hj).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT H C] scatterBody ≐ _
  simp only [scatterBody, RationalArithmetic.subst_select, subst_markedBit, GaussianRationalHorner.subst_qzero,
    subst_entry, subst_fstT, subst_sndT, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have mark : Γ ⊢[PRAAx] markedBit (fstT (pairT H C)) j ≐ markedBit H j := by
    ipra_congr (markedBit (var 0) (var 1) : PTm 2) with [fst_pair H C, .eqRefl j] using [subst_markedBit]
  exact GaussianRationalMonicReconstruction.select_congr mark (.eqRefl _)
    (entry_congr (snd_pair H C) (congrAp2 _ (.eqRefl _) (fst_pair H C)))

theorem scatter_unmarked (H N C j : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] markedBit H j ≐ zero) : Γ ⊢[PRAAx] entry (scatter H N C) j ≐ qzero :=
  (scatter_at H N C j hj).eqTrans (RationalArithmetic.select_zero _ _ _ h)

theorem scatter_retained (H N C j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount H N)) :
    Γ ⊢[PRAAx] entry (scatter H N C) (retainedColumn H N j) ≐ entry C j := by
  have chosen := sel_spec markedBody hj
  have bit := marked_one H (retainedColumn H N j) (retained_column_marked H N j hj)
  exact (scatter_at H N C (retainedColumn H N j) chosen.andE₁).eqTrans
    ((RationalArithmetic.select_one _ _ _ bit).eqTrans (entry_congr (.eqRefl _) chosen.andE₂.andE₂))

/-- Restricting a row is adjoint to inserting zeros in the vector used for its dot product. -/
theorem restricted_dot (B M N H C i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] rowDot (restrictColumns B M N H) (retainedCount H N) C i ≐ rowDot B N (scatter H N C) i := by
  let F := dotData B (scatter H N C) i
  have selected : Γ ⊢[PRAAx] rowDot (restrictColumns B M N H) (retainedCount H N) C i ≐
      sum (selectedBody markedBody dotBody) (retainedCount H N) (filteredData N H F) := by
    unfold rowDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let B' := Syn.shift B
    let M' := Syn.shift M
    let N' := Syn.shift N
    let H' := Syn.shift H
    let C' := Syn.shift C
    let i' := Syn.shift i
    let j : PTm (n + 1) := var 0
    let Δ := lt j (retainedCount H' N') :: Γ.map Fm.shift
    let L := scatter H' N' C'
    have hj : Δ ⊢[PRAAx] lt j (retainedCount H' N') := Prf.hyp0
    have read := restricted_lookup (Γ := Δ) B' M' N' H' i' j (Order.shift_lt hi).wk hj
    have lo := (dot_body_at (Γ := Δ) (restrictColumns B' M' N' H') C' i' j).eqTrans
      (qmul_congr read (.eqRefl _))
    have hi := (selected_body_at (Γ := Δ) markedBody dotBody N' H' (dotData B' L i') j).eqTrans
      ((dot_body_at B' L i' (retainedColumn H' N' j)).eqTrans
        (qmul_congr (.eqRefl _) (scatter_retained H' N' C' j hj)))
    simpa only [Δ, B', M', N', H', C', i', j, L, F, Syn.shift,
      subst_ap2, subst_restrictColumns, subst_scatter, subst_dotData, subst_filteredData]
      using lo.eqTrans hi.eqSymm
  have zeros : Γ ⊢[PRAAx] sum (maskBody markedBody dotBody) N (pairT H F) ≐ rowDot B N (scatter H N C) i := by
    unfold rowDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let B' := Syn.shift B
    let N' := Syn.shift N
    let H' := Syn.shift H
    let C' := Syn.shift C
    let i' := Syn.shift i
    let j : PTm (n + 1) := var 0
    let Δ := lt j N' :: Γ.map Fm.shift
    let L := scatter H' N' C'
    let F' := dotData B' L i'
    have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
    have h : Δ ⊢[PRAAx] inst2 (maskBody markedBody dotBody) j (pairT H' F') ≐ inst2 dotBody j F' := by
      refine .orE (eq_or_ne (inst2 markedBody j H') zero) ?_ (mask_kept _ _ _ _ _ Prf.hyp0)
      have noMark : (inst2 markedBody j H' ≐ zero) :: Δ ⊢[PRAAx] markedBit H' j ≐ zero := by
        simpa only [marked_body_at] using
          (Prf.hyp0 : (inst2 markedBody j H' ≐ zero) :: Δ ⊢[PRAAx] inst2 markedBody j H' ≐ zero)
      have dotZero := (dot_body_at B' L i' j).eqTrans
        ((qmul_congr (.eqRefl _) (scatter_unmarked H' N' C' j hj.wk noMark)).eqTrans (qmul_zero_right _))
      exact (mask_zero _ _ _ _ _ Prf.hyp0).eqTrans dotZero.eqSymm
    simpa only [Δ, B', N', H', C', i', j, L, F, F', Syn.shift, subst_pairT, subst_scatter, subst_dotData] using h
  exact selected.eqTrans ((filtered_sum markedBody dotBody N H F).eqTrans zeros)

end LeanProofs.IPRA.Analysis.GaussianRationalPivotColumnRestriction
