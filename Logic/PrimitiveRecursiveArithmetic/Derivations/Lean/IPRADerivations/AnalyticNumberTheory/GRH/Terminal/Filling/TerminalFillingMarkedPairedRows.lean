import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel

/-!
# Read global source rows through the actual marked selectors

The marking stores local fibre ordinals. A separate word for each
original fibre gives the corresponding global source row labels.
Compose these two selections before comparing the marked label matrix
with a paired prefix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkedPairedRows

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct distinctFrom subst_distinctFrom
  distinct_at)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at source_row_injective)
open TerminalDiagramRadix (marked_label_at marked_column_height)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid marked_rows_at)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials diagram_row_at)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid subst_fillingValid valid_at)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 330000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selectRowsBody : PTm 2 := entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

/-- Select global labels from one fibre, using actual local row
ordinals. -/
def selectedSourceRows (U S h : PTm n) : PTm n := sequence selectRowsBody h (pairT U S)

ipra_subst selectedSourceRows [subst_sequence, subst_pairT]

theorem selected_source_row_at (U S h r : PTm n) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] entry (selectedSourceRows U S h) r ≐ entry U (entry S r) := by
  refine (sequence_decode selectRowsBody hr).eqTrans ?_
  simp only [selectRowsBody, inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair U S) (entry_congr (snd_pair U S) (.eqRefl r))

private def globalRowsBody : PTm 2 :=
  let j := var 0
  let z := var 1
  selectedSourceRows (entry (sndT (sndT z)) j) (entry (fstT z) j) (height (entry (fstT (sndT z)) j))

/-- The actual marking's global row words in diagram order, with the
global rows of each original fibre supplied by (U). -/
def markedSourceRows (D P U d i : PTm n) : PTm n :=
  sequence globalRowsBody d (pairT (entry P i) (pairT D U))

ipra_subst markedSourceRows [subst_sequence, subst_pairT, subst_entry]

theorem marked_source_rows_at (D P U d i j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (markedSourceRows D P U d i) j ≐ selectedSourceRows
      (entry U j) (entry (entry P i) j) (height (entry D j)) := by
  refine (sequence_decode globalRowsBody hj).eqTrans ?_
  simp only [globalRowsBody, inst2, subst_selectedSourceRows, subst_entry, subst_height,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) (entry P i) (pairT D U)
  ipra_congr (selectedSourceRows (entry (var 0) (var 3)) (entry (var 1) (var 3))
    (height (entry (var 2) (var 3))) : PTm 4)
    with [tail.sndE, fst_pair _ _, tail.fstE, .eqRefl j]

private def originalLabelMatrix (D j : PTm n) : PTm n := scalarFields (fstT (entry D j)) 0
private def originalColumnSelector (D j : PTm n) : PTm n := scalarFields (fstT (entry D j)) 3
private def markedLabelMatrix (D P d C i j : PTm n) : PTm n :=
  fstT (entry (entry (diagramPolynomials D P d C) i) j)

ipra_subst originalLabelMatrix [subst_scalarFields, subst_fstT, subst_entry]
ipra_subst originalColumnSelector [subst_scalarFields, subst_fstT, subst_entry]
ipra_subst markedLabelMatrix [subst_fstT, subst_entry, subst_diagramPolynomials]

/-- The column selector chooses its initial ordinal positions. -/
def initialColumns (Q h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ entry (Syn.shift Q) (var 0) ≐ var 0)

ipra_subst initialColumns [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_entry]

private theorem initial_column_at (Q h c : PTm n) (initial : Γ ⊢[PRAAx] initialColumns Q h)
    (hc : Γ ⊢[PRAAx] lt c h) : Γ ⊢[PRAAx] entry Q c ≐ c := by
  have gate : Γ ⊢[PRAAx] lt c h ⟶ entry Q c ≐ c := by
    unfold initialColumns at initial
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry] using initial.allE c
  exact .impE gate hc

/-- The original fibre matrix pairs its global row labels with column
ordinals, and the column selector reads the first columns. -/
def originalSourcePairs (D U j : PTm n) : Fm PTm n :=
  pairedPrefix (originalLabelMatrix D j) (entry U j) (dimension (entry D j)) ⋏
    initialColumns (originalColumnSelector D j) (height (entry D j))

ipra_subst originalSourcePairs [subst_pairedPrefix, subst_originalLabelMatrix, subst_entry, subst_dimension,
  subst_initialColumns, subst_originalColumnSelector, subst_height]

/-- Read the actual marked label using the selected global fibre row
and the unchanged prefix column ordinal. -/
theorem marked_source_pair_at (D P U d C i j r c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j d)
    (valid : Γ ⊢[PRAAx] fillingValid D d) (marking : Γ ⊢[PRAAx] markedRowsValid D P d C)
    (pairs : Γ ⊢[PRAAx] originalSourcePairs D U j)
    (hr : Γ ⊢[PRAAx] lt r (height (entry D j))) (hc : Γ ⊢[PRAAx] lt c (height (entry D j))) :
    Γ ⊢[PRAAx] cell (markedLabelMatrix D P d C i j) r c ≐
      pairT (entry (entry (markedSourceRows D P U d i) j) r) c := by
  let S := entry (entry P i) j
  let Q := originalColumnSelector D j
  let h := height (entry D j)
  let m := dimension (entry D j)
  have rowRange : Γ ⊢[PRAAx] selectionIn S h m :=
    diagram_row_at D (entry P i) d j (marked_rows_at D P d C i marking hi) hj
  have colRange : Γ ⊢[PRAAx] selectionIn Q h m := (valid_at D d j valid hj).andE₂
  have paired := paired_prefix_at (originalLabelMatrix D j) (entry U j) m (entry S r) (entry Q c) pairs.andE₁
    (selection_in_at rowRange hr) (selection_in_at colRange hc)
  have global : Γ ⊢[PRAAx] entry (entry (markedSourceRows D P U d i) j) r ≐ entry (entry U j) (entry S r) :=
    (entry_congr (marked_source_rows_at D P U d i j hj) (.eqRefl r)).eqTrans
      (selected_source_row_at (entry U j) S h r hr)
  exact (marked_label_at D P d C i j r c hi hj hr hc).eqTrans
    (paired.eqTrans (congrPairT global.eqSymm (initial_column_at Q h c pairs.andE₂ hc)))

/-- The actual marked factor is a paired prefix, with its global
row word computed from the fibre map and marking selectors. -/
theorem marked_source_paired_prefix (D P U d C i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j d)
    (valid : Γ ⊢[PRAAx] fillingValid D d) (marking : Γ ⊢[PRAAx] markedRowsValid D P d C)
    (pairs : Γ ⊢[PRAAx] originalSourcePairs D U j) :
    Γ ⊢[PRAAx] pairedPrefix (markedLabelMatrix D P d C i j) (entry (markedSourceRows D P U d i) j)
      (height (entry D j)) := by
  unfold pairedPrefix
  refine .allI (.impI (.allI (.impI ?_)))
  let D' := Syn.shift (Syn.shift D)
  let P' := Syn.shift (Syn.shift P)
  let U' := Syn.shift (Syn.shift U)
  let d' := Syn.shift (Syn.shift d)
  let C' := Syn.shift (Syn.shift C)
  let i' := Syn.shift (Syn.shift i)
  let j' := Syn.shift (Syn.shift j)
  let m' := height (entry D' j')
  let r : PTm (n+1+1) := var 1
  let c : PTm (n+1+1) := var 0
  let Δ := lt c m' :: (lt (var 0) (Syn.shift (height (entry D j))) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m' := by
    simpa only [Δ, D', j', m', r, List.map_cons, Fm.shift, Syn.shift, subst_lt, subst_height, subst_entry,
      Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (height (entry D j)))).shift)
  have hc : Δ ⊢[PRAAx] lt c m' := Prf.hyp0
  have hi' : Δ ⊢[PRAAx] lt i' C' := (Order.shift_lt (Order.shift_lt hi)).wk.wk
  have hj' : Δ ⊢[PRAAx] lt j' d' := (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have valid' : Δ ⊢[PRAAx] fillingValid D' d' := by
    simpa only [Δ, D', d', List.map_cons, Fm.shift, Syn.shift, subst_fillingValid] using valid.shift.shift.wk.wk
  have marking' : Δ ⊢[PRAAx] markedRowsValid D' P' d' C' := by
    simpa only [Δ, D', P', d', C', List.map_cons, Fm.shift, Syn.shift, subst_markedRowsValid] using marking.shift.shift.wk.wk
  have pairs' : Δ ⊢[PRAAx] originalSourcePairs D' U' j' := by
    simpa only [Δ, D', U', j', List.map_cons, Fm.shift, Syn.shift, subst_originalSourcePairs] using pairs.shift.shift.wk.wk
  have actual := marked_source_pair_at D' P' U' d' C' i' j' r c hi' hj' valid' marking' pairs' hr hc
  simpa only [Δ, List.map_cons, D', P', U', d', C', i', j', r, c, m',
    Syn.shift, subst_markedLabelMatrix, subst_markedSourceRows, subst_height, subst_entry, Syn.subst_var,
    Fin.succ_zero_eq_one] using actual

private theorem selected_source_rows_different (U S h m i j : PTm n)
    (range : Γ ⊢[PRAAx] selectionIn S h m)
    (fibre : Γ ⊢[PRAAx] distinct U m) (selectors : Γ ⊢[PRAAx] distinct S h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] neg (entry (selectedSourceRows U S h) i ≐ entry (selectedSourceRows U S h) j) := by
  let G := selectedSourceRows U S h
  let Δ := (entry G i ≐ entry G j) :: Γ
  refine .impI (.impE (distinct_at S h i j selectors.wk hi.wk hj.wk) ?_)
  have hj' := lt_of_lt_of_le hj (LeanProofs.IPRA.le_of_lt hi)
  have encoded : Δ ⊢[PRAAx] entry U (entry S i) ≐ entry U (entry S j) :=
    (selected_source_row_at U S h i hi.wk).eqSymm.eqTrans
      (Prf.hyp0.eqTrans (selected_source_row_at U S h j hj'.wk))
  exact source_row_injective U m (entry S i) (entry S j) fibre.wk
    (selection_in_at range.wk hi.wk) (selection_in_at range.wk hj'.wk) encoded

/-- Distinct local selectors into an injective original fibre map
give distinct global rows. Range validity alone does not assert
that the local selectors are distinct. -/
theorem selected_source_rows_distinct (U S h m : PTm n)
    (range : Γ ⊢[PRAAx] selectionIn S h m)
    (fibre : Γ ⊢[PRAAx] distinct U m) (selectors : Γ ⊢[PRAAx] distinct S h) :
    Γ ⊢[PRAAx] distinct (selectedSourceRows U S h) h := by
  unfold distinct distinctFrom
  refine .allI (.impI (.allI (.impI ?_)))
  let U' := Syn.shift (Syn.shift U)
  let S' := Syn.shift (Syn.shift S)
  let h' := Syn.shift (Syn.shift h)
  let m' := Syn.shift (Syn.shift m)
  let i : PTm (n+1+1) := var 1
  let j : PTm (n+1+1) := var 0
  let Δ := lt j i :: (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i h' := by
    simpa only [Δ, h', i, j, List.map_cons, Fm.shift, Syn.shift, subst_lt, Syn.subst_var,
      Fin.succ_zero_eq_one] using (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift h)).shift)
  have hj : Δ ⊢[PRAAx] lt j i := Prf.hyp0
  have range' : Δ ⊢[PRAAx] selectionIn S' h' m' := by
    simpa only [Δ, S', h', m', List.map_cons, Fm.shift, Syn.shift, subst_selectionIn] using range.shift.shift.wk.wk
  have fibre' : Δ ⊢[PRAAx] distinct U' m' := by
    simpa only [Δ, U', m', List.map_cons, Fm.shift, Syn.shift, subst_distinct] using fibre.shift.shift.wk.wk
  have selectors' : Δ ⊢[PRAAx] distinct S' h' := by
    simpa only [Δ, S', h', List.map_cons, Fm.shift, Syn.shift, subst_distinct] using selectors.shift.shift.wk.wk
  simpa only [Δ, U', S', h', i, j, List.map_cons, Syn.shift, subst_selectedSourceRows, subst_entry,
    subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      selected_source_rows_different U' S' h' m' i j range' fibre' selectors' hi hj

/-- The compiled marking inherits distinctness of its global row word
when the original fibre map and actual local selectors are distinct. -/
theorem marked_source_rows_distinct (D P U d C i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C) (hj : Γ ⊢[PRAAx] lt j d)
    (marking : Γ ⊢[PRAAx] markedRowsValid D P d C)
    (fibre : Γ ⊢[PRAAx] distinct (entry U j) (dimension (entry D j)))
    (selectors : Γ ⊢[PRAAx] distinct (entry (entry P i) j) (height (entry D j))) :
    Γ ⊢[PRAAx] distinct (entry (markedSourceRows D P U d i) j) (height (entry D j)) := by
  let S := entry (entry P i) j
  let h := height (entry D j)
  have range := diagram_row_at D (entry P i) d j (marked_rows_at D P d C i marking hi) hj
  have fact := selected_source_rows_distinct (entry U j) S h (dimension (entry D j)) range fibre selectors
  have read := marked_source_rows_at D P U d i j hj
  let φ : Fm PTm 2 := distinct (var 0) (var 1)
  let left : Fin 2 → PTm n := ![selectedSourceRows (entry U j) S h, h]
  let right : Fin 2 → PTm n := ![entry (markedSourceRows D P U d i) j, h]
  have equal (k : Fin 2) : Γ ⊢[PRAAx] left k ≐ right k := by
    fin_cases k
    · exact read.eqSymm
    · exact .eqRefl h
  have before : Γ ⊢[PRAAx] φ.subst left := by
    simpa only [φ, left, subst_distinct, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using fact
  simpa only [φ, right, subst_distinct, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    Prf.eqSubst φ left right equal before

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkedPairedRows
