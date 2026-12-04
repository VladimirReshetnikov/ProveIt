import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# Compile finite filling families for the original diagram

A finite marking lists one row choice per box, with the height and the
row alphabet taken from the original diagram. The standard readback
identifies every selected label in the marked products of minors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingReading

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_eq holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (marked_column_height)
open TerminalFillingDiagramRows (diagramPolynomials diagram_polynomial_at rowLabels label_height_at
  label_matrix_at label_rows_at label_columns_at)
open TerminalFillingPolynomialProduct (column)
open TerminalFillingProductAction (height dimension selectedLabelColumn selected_label_column_at)
open TerminalFillingSelectedSpecialization (selectLabels selected_label_at)
open TerminalSignedTableReading (vectorCode vector_entry)

open scoped Fm BigOperators

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

abbrev Columns (d : PTm k) (e : Fin k → ℕ) := Fin (termValue d e)

abbrev Height (D d : PTm k) (e : Fin k → ℕ) (j : Columns d e) :=
  Fin (termValue (height (entry D (num j.val))) e)

abbrev Rows (D d : PTm k) (e : Fin k → ℕ) (j : Columns d e) :=
  Fin (termValue (dimension (entry D (num j.val))) e)

/-- An arbitrary in-range row word for each column, with the original ordering of the boxes. -/
abbrev Filling (D d : PTm k) (e : Fin k → ℕ) :=
  (j : Columns d e) → Height D d e j → Rows D d e j

/-- Encode a finite family as the nested sequence consumed by `diagramPolynomials`. -/
def fillingFamilyCode (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e) : PTm k :=
  vectorCode fun i => vectorCode fun j => vectorCode fun r => num (A i j r).val

theorem family_row_at (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e)
    (i : Fin (termValue count e)) (j : Columns d e) (r : Height D d e j) :
    Γ ⊢[PRAAx] entry (entry (entry (fillingFamilyCode D d count e A) (num i.val))
      (num j.val)) (num r.val) ≐ num (A i j r).val := by
  unfold fillingFamilyCode
  exact (entry_congr (entry_congr (vector_entry _ i) (.eqRefl _)) (.eqRefl _)).eqTrans
    ((entry_congr (vector_entry _ j) (.eqRefl _)).eqTrans (vector_entry _ r))

/-- The original diagram cell with the row and prefix position selected by the marking. -/
theorem original_label_at (D P d count i j r c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j d)
    (hr : Γ ⊢[PRAAx] lt r (height (entry D j)))
    (hc : Γ ⊢[PRAAx] lt c (height (entry D j))) :
    Γ ⊢[PRAAx] cell (fstT (entry (entry (diagramPolynomials D P d count) i) j)) r c ≐
      cell (scalarFields (fstT (entry D j)) 0) (entry (entry (entry P i) j) r)
        (entry (scalarFields (fstT (entry D j)) 3) c) := by
  let F := rowLabels D (entry P i) d
  let a := entry F j
  let E := scalarFields (fstT a) 0
  let R := scalarFields (fstT a) 2
  let C := scalarFields (fstT a) 3
  have rows := diagram_polynomial_at D P d count i hi
  have read := (entry_congr rows (.eqRefl j)).eqTrans (selected_label_column_at F d j hj)
  have head := (congrFst read).eqTrans (fst_pair (selectLabels E R C (height a)) (height a))
  have hs := (label_height_at D (entry P i) d j hj).eqSymm
  have selected := selected_label_at E R C (height a) r c (lt_congr (.eqRefl r) hs hr)
    (lt_congr (.eqRefl c) hs hc)
  have h : Γ ⊢[PRAAx] cell (fstT (entry (entry (diagramPolynomials D P d count) i) j)) r c ≐
      cell (selectLabels E R C (height a)) r c := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [head, .eqRefl r, .eqRefl c]
  refine h.eqTrans (selected.eqTrans ?_)
  ipra_congr (cell (var 0) (entry (var 1) (var 2)) (entry (var 3) (var 4)) : PTm 5) with
    [label_matrix_at D (entry P i) d j hj, label_rows_at D (entry P i) d j hj,
      .eqRefl r, label_columns_at D (entry P i) d j hj, .eqRefl c]

/-- Read the original raw variable label at a row and a selected column position. -/
def originalLabel (D d : PTm k) (e : Fin k → ℕ) (j : Columns d e)
    (r : Rows D d e j) (c : Height D d e j) : ℕ :=
  let a := entry D (num j.val)
  termValue (cell (scalarFields (fstT a) 0) (num r.val)
    (entry (scalarFields (fstT a) 3) (num c.val))) e

private theorem holds_numeral_lt (a : PTm k) (e : Fin k → ℕ) (i : Fin (termValue a e)) :
    naturalTerms.Holds (lt (num i.val) a) e :=
  (holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt)

theorem read_marked_height (D P d count : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue count e)) (j : Columns d e) :
    termValue (sndT (entry (entry (diagramPolynomials D P d count) (num i.val)) (num j.val))) e =
      termValue (height (entry D (num j.val))) e := by
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i.val) count ⟶ lt (num j.val) d ⟶
      sndT (entry (entry (diagramPolynomials D P d count) (num i.val)) (num j.val)) ≐
        height (entry D (num j.val)) :=
    .impI (.impI (marked_column_height D P d count _ _ Prf.hyp1 Prf.hyp0))
  exact naturalTerms_sound h e (by simp) (holds_numeral_lt count e i)
    (holds_numeral_lt d e j)

theorem read_original_label (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e)
    (i : Fin (termValue count e)) (j : Columns d e) (r c : Height D d e j) :
    termValue (cell (fstT (entry (entry (diagramPolynomials D
      (fillingFamilyCode D d count e A) d count) (num i.val)) (num j.val)))
      (num r.val) (num c.val)) e = originalLabel D d e j (A i j r) c := by
  let P := fillingFamilyCode D d count e A
  let E := scalarFields (fstT (entry D (num j.val))) 0
  let Q := scalarFields (fstT (entry D (num j.val))) 3
  have q : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i.val) count ⟶ lt (num j.val) d ⟶
      lt (num r.val) (height (entry D (num j.val))) ⟶
      lt (num c.val) (height (entry D (num j.val))) ⟶
      cell (fstT (entry (entry (diagramPolynomials D P d count) (num i.val)) (num j.val)))
        (num r.val) (num c.val) ≐
        cell E (entry (entry (entry P (num i.val)) (num j.val)) (num r.val)) (entry Q (num c.val)) :=
    .impI (.impI (.impI (.impI (original_label_at D P d count _ _ _ _
      Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))
  have hr := holds_numeral_lt (height (entry D (num j.val))) e r
  have hc := holds_numeral_lt (height (entry D (num j.val))) e c
  have h := naturalTerms_sound q e (by simp) (holds_numeral_lt count e i)
    (holds_numeral_lt d e j) hr hc
  have row : ([] : List (Fm PTm k)) ⊢[PRAAx]
      cell E (entry (entry (entry P (num i.val)) (num j.val)) (num r.val)) (entry Q (num c.val)) ≐
        cell E (num (A i j r).val) (entry Q (num c.val)) := by
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl _, family_row_at D d count e A i j r, .eqRefl _]
  exact h.trans (StandardArithmetic.eval_eq e row)

theorem read_marked_rows_lt (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e)
    (i : Fin (termValue count e)) (j : Columns d e) (r : Height D d e j) :
    termValue (entry (entry (entry (fillingFamilyCode D d count e A) (num i.val))
      (num j.val)) (num r.val)) e < termValue (dimension (entry D (num j.val))) e := by
  rw [StandardArithmetic.eval_eq e (family_row_at D d count e A i j r), eval_numeral]
  exact (A i j r).isLt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingReading
