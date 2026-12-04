import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

/-!
# Rows of the compact filling diagram

The fixed diagram stores the full variable labels and the selected
columns. Each marked or increasing filling supplies only its selected
rows. This presentation makes the shape and the count of increasing
fillings common across the scalar grid.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (scalarData subst_scalarData scalarFields subst_scalarFields)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalFillingMinorAction (selectionIn subst_selectionIn)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalFillingProductAction
  (columnData subst_columnData dimension subst_dimension height subst_height
    sameColumnShape subst_sameColumnShape fillingValid subst_fillingValid columnValid subst_columnValid
    valid_at selection_transport fillingRadix subst_fillingRadix retainedFillingCount subst_retainedFillingCount
    retainedFillingWord subst_retainedFillingWord compact_rows_in_range selectedLabelColumns subst_selectedLabelColumns)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def replaceRows (c p : PTm n) : PTm n :=
  columnData (scalarFields (fstT c) 0) zero p (scalarFields (fstT c) 3) (dimension c) (height c)

ipra_subst replaceRows [subst_columnData,subst_scalarFields,subst_fstT,PTm.subst_zero,subst_dimension,subst_height]

private def labelBody : PTm 2 :=
  replaceRows (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

/-- Insert one filling into the fixed diagram. -/
def rowLabels (D P d : PTm n) : PTm n := sequence labelBody d (pairT D P)

ipra_subst rowLabels [subst_sequence,subst_pairT]

private theorem labels_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (rowLabels D P d) k ≐ replaceRows (entry D k) (entry P k) := by
  refine (sequence_decode labelBody hk (x := pairT D P)).eqTrans ?_
  simp only [labelBody,inst2,subst_replaceRows,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (replaceRows (entry (var 0) (var 2)) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair D P,snd_pair D P,.eqRefl k]

private theorem label_data_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let c := entry D k
    let a := scalarFields (fstT c) 0
    let q := scalarFields (fstT c) 3
    Γ ⊢[PRAAx] fstT (entry (rowLabels D P d) k) ≐ scalarData a zero (entry P k) q := by
  let c := entry D k
  let a := scalarFields (fstT c) 0
  let q := scalarFields (fstT c) 3
  exact (congrFst (labels_at D P d k hk)).eqTrans
    (fst_pair (scalarData a zero (entry P k) q) (pairT (dimension c) (height c)))

theorem label_rows_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (rowLabels D P d) k)) 2 ≐ entry P k :=
  (label_data_at D P d k hk).sndE.sndE.fstE

theorem label_columns_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (rowLabels D P d) k)) 3 ≐
      scalarFields (fstT (entry D k)) 3 :=
  (label_data_at D P d k hk).sndE.sndE.sndE

theorem label_matrix_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (rowLabels D P d) k)) 0 ≐
      scalarFields (fstT (entry D k)) 0 :=
  (label_data_at D P d k hk).fstE

private theorem label_bounds_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] sndT (entry (rowLabels D P d) k) ≐ pairT (dimension (entry D k)) (height (entry D k)) := by
  let c := entry D k
  exact (congrSnd (labels_at D P d k hk)).eqTrans
    (snd_pair (scalarData (scalarFields (fstT c) 0) zero (entry P k) (scalarFields (fstT c) 3))
      (pairT (dimension c) (height c)))

theorem label_dimension_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry (rowLabels D P d) k) ≐ dimension (entry D k) :=
  (label_bounds_at D P d k hk).fstE

theorem label_height_at (D P d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] height (entry (rowLabels D P d) k) ≐ height (entry D k) :=
  (label_bounds_at D P d k hk).sndE

theorem row_label_shape (D P d : PTm n) : Γ ⊢[PRAAx] sameColumnShape (rowLabels D P d) D d := by
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let P' := Syn.shift P
  let d' := Syn.shift d
  let Δ := lt (var 0) d' :: Γ.map Fm.shift
  have e := (label_dimension_at (Γ := Δ) D' P' d' (var 0) Prf.hyp0).andI
    (label_height_at D' P' d' (var 0) Prf.hyp0)
  simpa only [Δ,D',P',d',Syn.shift,subst_rowLabels] using e

theorem same_shape_at (F G d k : PTm n) (h : Γ ⊢[PRAAx] sameColumnShape F G d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] (dimension (entry F k) ≐ dimension (entry G k)) ⋏
      (height (entry F k) ≐ height (entry G k)) := by
  refine .impE ?_ hk
  simpa only [sameColumnShape,Fm.subst_imp,Fm.subst_and,Fm.subst_eq,subst_lt,
    subst_dimension,subst_height,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE k

theorem same_shape_trans (F G H d : PTm n) (hf : Γ ⊢[PRAAx] sameColumnShape F G d)
    (hg : Γ ⊢[PRAAx] sameColumnShape G H d) : Γ ⊢[PRAAx] sameColumnShape F H d := by
  refine .allI (.impI ?_)
  have f := Prf.impE hf.allOpen.wk Prf.hyp0
  have g := Prf.impE hg.allOpen.wk Prf.hyp0
  exact (f.andE₁.eqTrans g.andE₁).andI (f.andE₂.eqTrans g.andE₂)

/-- The chosen rows lie within the original diagram, column by column. -/
def diagramRowValid (D P d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶
    selectionIn (entry (Syn.shift P) (var 0)) (height (entry (Syn.shift D) (var 0)))
      (dimension (entry (Syn.shift D) (var 0))))

ipra_subst diagramRowValid
  [Syn.subst_shift,Syn.shift_subst,subst_selectionIn,subst_entry,subst_height,subst_dimension]

theorem diagram_row_at (D P d k : PTm n) (h : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] selectionIn (entry P k) (height (entry D k)) (dimension (entry D k)) := by
  have step : Γ ⊢[PRAAx] lt k d ⟶ selectionIn (entry P k) (height (entry D k)) (dimension (entry D k)) := by
    simpa only [diagramRowValid,Fm.subst_imp,subst_lt,subst_selectionIn,subst_entry,subst_height,subst_dimension,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE k
  exact .impE step hk

private theorem row_labels_valid_at (D P d k : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hk : Γ ⊢[PRAAx] lt k d) : Γ ⊢[PRAAx] columnValid (entry (rowLabels D P d) k) := by
  let a := entry (rowLabels D P d) k
  let c := entry D k
  have hr : Γ ⊢[PRAAx] scalarFields (fstT a) 2 ≐ entry P k := label_rows_at D P d k hk
  have hc : Γ ⊢[PRAAx] scalarFields (fstT a) 3 ≐ scalarFields (fstT c) 3 := label_columns_at D P d k hk
  have selected : Γ ⊢[PRAAx] selectionIn (scalarFields (fstT c) 3) (height c) (dimension c) :=
    (valid_at D d k hd hk).andE₂
  have h : Γ ⊢[PRAAx] height a ≐ height c := label_height_at D P d k hk
  have N : Γ ⊢[PRAAx] dimension a ≐ dimension c := label_dimension_at D P d k hk
  exact .andI (selection_transport hr h N (diagram_row_at D P d k hp hk))
    (selection_transport hc h N selected)

theorem row_labels_valid (D P d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) : Γ ⊢[PRAAx] fillingValid (rowLabels D P d) d := by
  unfold fillingValid
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let P' := Syn.shift P
  let d' := Syn.shift d
  let k : PTm (n+1) := var 0
  let Δ := lt k d' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] fillingValid D' d' := by
    simpa only [Δ,D',d',Fm.shift,Syn.shift,subst_fillingValid] using hd.shift.wk
  have ps : Δ ⊢[PRAAx] diagramRowValid D' P' d' := by
    simpa only [Δ,D',P',d',Fm.shift,Syn.shift,subst_diagramRowValid] using hp.shift.wk
  simpa only [Δ,D',P',d',k,Syn.shift,subst_rowLabels] using
    row_labels_valid_at (Γ := Δ) D' P' d' k hs ps Prf.hyp0

private def decodedColumn (D d i k : PTm n) : PTm n :=
  let c := entry D k
  digitRows (dimension c) (height c) (digit (fillingRadix D d) (retainedFillingWord D d i) k)

ipra_subst decodedColumn
  [subst_digitRows,subst_dimension,subst_height,subst_entry,subst_digit,subst_fillingRadix,subst_retainedFillingWord]

private def decodedBody : PTm 2 :=
  decodedColumn (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Decode a retained ordinal into its complete list of increasing row selections. -/
def decodedFilling (D d i : PTm n) : PTm n := sequence decodedBody d (pairT D (pairT d i))

ipra_subst decodedFilling [subst_sequence,subst_pairT]

theorem decoded_filling_at (D d i k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (decodedFilling D d i) k ≐
      digitRows (dimension (entry D k)) (height (entry D k))
        (digit (fillingRadix D d) (retainedFillingWord D d i) k) := by
  refine (sequence_decode decodedBody hk (x := pairT D (pairT d i))).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 decodedBody k (pairT D (pairT d i)) ≐ decodedColumn D d i k
  simp only [decodedBody,inst2,subst_decodedColumn,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) D (pairT d i)
  ipra_congr (decodedColumn (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair D (pairT d i),tail.fstE,tail.sndE,.eqRefl k]

theorem decoded_valid (D d i : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) : Γ ⊢[PRAAx] diagramRowValid D (decodedFilling D d i) d := by
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let d' := Syn.shift d
  let i' := Syn.shift i
  let k : PTm (n+1) := var 0
  let Δ := lt k d' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] fillingValid D' d' := by
    simpa only [Δ,D',d',Fm.shift,Syn.shift,subst_fillingValid] using hd.shift.wk
  have e := selection_transport (decoded_filling_at (Γ := Δ) D' d' i' k Prf.hyp0) (.eqRefl _) (.eqRefl _)
    (compact_rows_in_range D' d' i' k hs Prf.hyp0)
  simpa only [Δ,D',d',i',k,Syn.shift,subst_decodedFilling] using e

private def compactRowsBody : PTm 2 := decodedFilling (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The actual compact list of increasing fillings of the fixed diagram. -/
def increasingFillings (D d : PTm n) : PTm n :=
  sequence compactRowsBody (retainedFillingCount D d) (pairT D d)

ipra_subst increasingFillings [subst_sequence,subst_retainedFillingCount,subst_pairT]

theorem increasing_filling_at (D d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] entry (increasingFillings D d) i ≐ decodedFilling D d i := by
  refine (sequence_decode compactRowsBody hi (x := pairT D d)).eqTrans ?_
  simp only [compactRowsBody,inst2,subst_decodedFilling,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (decodedFilling (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair D d,snd_pair D d,.eqRefl i]

private def heightBody : PTm 2 := height (entry (var 1) (var 0))

/-- The heights used by the literal identity-minor matrix. -/
def diagramHeights (D d : PTm n) : PTm n := sequence heightBody d D

ipra_subst diagramHeights [subst_sequence]

theorem height_at (D d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (diagramHeights D d) k ≐ height (entry D k) := by
  simpa only [diagramHeights,heightBody,inst2,subst_height,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using sequence_decode heightBody hk (x := D)

private def polynomialRow (D P d : PTm n) : PTm n := selectedLabelColumns (rowLabels D P d) d

ipra_subst polynomialRow [subst_selectedLabelColumns,subst_rowLabels]

private def polynomialRowsBody : PTm 2 :=
  polynomialRow (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

/-- Build the selected-variable records for every filling in an original list. -/
def diagramPolynomials (D P d s : PTm n) : PTm n :=
  sequence polynomialRowsBody s (pairT D (pairT P d))

ipra_subst diagramPolynomials [subst_sequence,subst_pairT]

theorem diagram_polynomial_at (D P d s i : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (diagramPolynomials D P d s) i ≐ selectedLabelColumns (rowLabels D (entry P i) d) d := by
  refine (sequence_decode polynomialRowsBody hi (x := pairT D (pairT P d))).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 polynomialRowsBody i (pairT D (pairT P d)) ≐ polynomialRow D (entry P i) d
  simp only [polynomialRowsBody,inst2,subst_polynomialRow,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) D (pairT P d)
  ipra_congr (polynomialRow (var 0) (entry (var 1) (var 2)) (var 3) : PTm 4)
    with [fst_pair D (pairT P d),tail.fstE,.eqRefl i,tail.sndE]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramRows
