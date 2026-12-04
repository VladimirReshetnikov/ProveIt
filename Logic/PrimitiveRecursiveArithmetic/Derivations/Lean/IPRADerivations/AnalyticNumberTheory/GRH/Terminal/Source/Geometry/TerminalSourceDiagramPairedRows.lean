import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkedPairedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramValidity
import IPRADerivations.Foundations.NumeralPrimes

/-!
# Paired rows for the original source diagram

The original source diagram supplies a separate fibre enumeration
for each column. Compute its global row word from that enumeration
and certify the paired matrix labels and unchanged column selectors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramPairedRows

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open TerminalFillingMarkingValidity (holds_bounded_all)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode labelTerm
  coded_dimension_at coded_height_at coded_label_at coded_column_prefix_at)
open TerminalSourceDiagramValidity (prove_source_code_valid)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalDiagramRadix (marked_column_height)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed)
open TerminalFillingRowProjection (rowAbsent)
open TerminalFillingSourceRowProjection (sourceRowLayout factorLayout source_row_layout_from_numerals)
open TerminalFillingProductAction (dimension height)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingMarkedPairedRows (originalSourcePairs initialColumns markedSourceRows
  marked_source_paired_prefix marked_source_rows_distinct)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

private def fibreWord (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) : PTm 0 :=
  vectorCode fun r : Fin (A.dimensions j) => num (A.enumeration (A.fibre j r).val).val

/-- The global row number of each local fibre ordinal, using the
particular fibre equivalences that encoded the original matrices. -/
def sourceFibreRows (A : PrefixDiagram Row Colour n m colour colourAt) : PTm 0 :=
  vectorCode (fibreWord A)

theorem source_fibre_row_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (r : Fin (A.dimensions j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (entry (sourceFibreRows A) (num j.val)) (num r.val) ≐
      num (A.enumeration (A.fibre j r).val).val :=
  (entry_congr (vector_entry (fibreWord A) j) (.eqRefl _)).eqTrans (vector_entry _ r)

private def pairsSyntax (D U j : PTm 0) : BFm 0 :=
  let a := entry D j
  let E := scalarFields (fstT a) 0
  let R := entry U j
  let Q := scalarFields (fstT a) 3
  let d := dimension a
  .and (.all d (.all (Syn.shift d) (.eq
    (cell (Syn.shift (Syn.shift E)) (var 1) (var 0))
    (pairT (entry (Syn.shift (Syn.shift R)) (var 1)) (var 0)))))
    (.all (height a) (.eq (entry (Syn.shift Q) (var 0)) (var 0)))

private theorem pairs_formula (D U j : PTm 0) : formula (pairsSyntax D U j) = originalSourcePairs D U j := rfl

private theorem original_source_pairs_hold (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    naturalTerms.Holds (formula (pairsSyntax (sourceDiagramCode A) (sourceFibreRows A) (num j.val))) Assignment := by
  let a := entry (sourceDiagramCode A) (num j.val)
  let E := scalarFields (fstT a) 0
  let R := entry (sourceFibreRows A) (num j.val)
  let Q := scalarFields (fstT a) 3
  let d := dimension a
  let h := height a
  have dimValue : termValue d Assignment = A.dimensions j :=
    (StandardArithmetic.eval_eq Assignment (coded_dimension_at A j)).trans (eval_numeral _ _)
  have heightValue : termValue h Assignment = A.heights j :=
    (StandardArithmetic.eval_eq Assignment (coded_height_at A j)).trans (eval_numeral _ _)
  refine ⟨?_, ?_⟩
  · change naturalTerms.Holds (.all (lt (var 0) (Syn.shift d) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift d)) ⟶
        cell (Syn.shift (Syn.shift E)) (var 1) (var 0) ≐
          pairT (entry (Syn.shift (Syn.shift R)) (var 1)) (var 0)))) Assignment
    apply holds_bounded_all
    intro r
    have inner : naturalTerms.Holds (.all (lt (var 0) (Syn.shift d) ⟶
      cell (Syn.shift E) (Syn.shift (num r.val)) (var 0) ≐
        pairT (entry (Syn.shift R) (Syn.shift (num r.val))) (var 0))) Assignment := by
      apply holds_bounded_all
      intro c
      have pair : ([] : List (Fm PTm 0)) ⊢[PRAAx] cell E (num r.val) (num c.val) ≐
          pairT (entry R (num r.val)) (num c.val) :=
        (coded_label_at A j (r.cast dimValue) (c.cast dimValue)).eqTrans
          (congrPairT (source_fibre_row_at A j (r.cast dimValue)).eqSymm (.eqRefl _))
      simpa only [Fm.subst_eq, subst_cell, subst_pairT, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        naturalTerms_sound pair Assignment (by simp)
    simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell, subst_pairT, subst_entry,
      Syn.subst_var, Syn.up_zero, Syn.up_one, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift'] using inner
  · change naturalTerms.Holds (.all (lt (var 0) (Syn.shift h) ⟶ entry (Syn.shift Q) (var 0) ≐ var 0)) Assignment
    apply holds_bounded_all
    intro c
    have atColumn : naturalTerms.Holds (entry Q (num c.val) ≐ num c.val) Assignment :=
      naturalTerms_sound (coded_column_prefix_at (Γ := []) A j (c.cast heightValue)) Assignment (by simp)
    simpa only [Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atColumn

private theorem empty_subst : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := by
  funext i
  exact i.elim0

/-- The original source fibre rows certify the actual matrix pairs
and the literal initial column selectors. -/
theorem original_source_pairs (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalSourcePairs (sourceDiagramCode A) (sourceFibreRows A) (num j.val) := by
  have h := prove_bounded_at_numerals _ Assignment (original_source_pairs_hold A j)
  simpa only [empty_subst, Fm.subst_id, pairs_formula] using h

private def distinctSyntax (R d : PTm 0) : BFm 0 :=
  .all d (.all (var 0) (.not (.eq (entry (Syn.shift (Syn.shift R)) (var 1))
    (entry (Syn.shift (Syn.shift R)) (var 0)))))

private theorem distinct_formula (R d : PTm 0) : formula (distinctSyntax R d) = distinct R d := rfl

private theorem distinct_holds_of_injective_readback (R d : PTm 0)
    (injective : Function.Injective (fun i : Fin (termValue d Assignment) =>
      termValue (entry R (num i.val)) Assignment)) :
    naturalTerms.Holds (formula (distinctSyntax R d)) Assignment := by
  change naturalTerms.Holds (.all (lt (var 0) (Syn.shift d) ⟶
    .all (lt (var 0) (var 1) ⟶ neg (entry (Syn.shift (Syn.shift R)) (var 1) ≐
      entry (Syn.shift (Syn.shift R)) (var 0))))) Assignment
  apply holds_bounded_all
  intro r
  have inner : naturalTerms.Holds (.all (lt (var 0) (Syn.shift (num r.val)) ⟶
      neg (entry (Syn.shift R) (Syn.shift (num r.val)) ≐ entry (Syn.shift R) (var 0)))) Assignment := by
    apply holds_bounded_all
    intro c
    have hc : c.val < r.val := by simpa only [eval_numeral] using c.isLt
    let c' : Fin (termValue d Assignment) := ⟨c.val, hc.trans r.isLt⟩
    have different : naturalTerms.Holds (neg (entry R (num r.val) ≐ entry R (num c.val))) Assignment := by
      intro eq
      exact (Nat.ne_of_lt hc) (congrArg Fin.val (injective (a₁ := r) (a₂ := c') eq)).symm
    simpa only [subst_neg, Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using different
  simpa only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_entry, Syn.subst_var,
    Syn.up_zero, Syn.up_one, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift'] using inner

/-- Certify distinct entries of a fixed numerical row word from
injectivity of its standard-model readback. -/
theorem distinct_of_injective_readback (R d : PTm 0)
    (injective : Function.Injective (fun i : Fin (termValue d Assignment) =>
      termValue (entry R (num i.val)) Assignment)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] distinct R d := by
  have h := prove_bounded_at_numerals _ Assignment (distinct_holds_of_injective_readback R d injective)
  simpa only [empty_subst, Fm.subst_id, distinct_formula] using h

/-- Distinct local ordinals of an original source fibre have distinct
global row labels. -/
theorem source_fibre_distinct (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] distinct (entry (sourceFibreRows A) (num j.val))
      (dimension (entry (sourceDiagramCode A) (num j.val))) := by
  apply distinct_of_injective_readback
  intro r c eq
  have dimValue : termValue (dimension (entry (sourceDiagramCode A) (num j.val))) Assignment = A.dimensions j :=
    (StandardArithmetic.eval_eq Assignment (coded_dimension_at A j)).trans (eval_numeral _ _)
  let r' := r.cast dimValue
  let c' := c.cast dimValue
  have readR := (StandardArithmetic.eval_eq Assignment (source_fibre_row_at A j r')).trans (eval_numeral _ _)
  have readC := (StandardArithmetic.eval_eq Assignment (source_fibre_row_at A j c')).trans (eval_numeral _ _)
  have global := Fin.ext (readR.symm.trans (eq.trans readC))
  have localEq := (A.fibre j).injective (Subtype.ext (A.enumeration.injective global))
  exact Fin.ext (congrArg (fun x : Fin (A.dimensions j) => x.val) localEq)

/-- In the compiled source diagram, every actual marked factor has
paired labels for its computed global row word. -/
theorem source_marking_paired_prefix (A : PrefixDiagram Row Colour n m colour colourAt)
    (P C i : PTm 0) (j : Fin m)
    (hi : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i C)
    (marking : ([] : List (Fm PTm 0)) ⊢[PRAAx] markedRowsValid (sourceDiagramCode A) P (num m) C) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] pairedPrefix
      (fstT (entry (entry (diagramPolynomials (sourceDiagramCode A) P (num m) C) i) (num j.val)))
      (entry (markedSourceRows (sourceDiagramCode A) P (sourceFibreRows A) (num m) i) (num j.val))
      (height (entry (sourceDiagramCode A) (num j.val))) :=
  marked_source_paired_prefix _ P _ (num m) C i (num j.val) hi (num_lt j.isLt)
    (prove_source_code_valid A) marking (original_source_pairs A j)

/-- A source marking uses distinct global rows in a factor whenever
its local marked selectors are distinct. -/
theorem source_marking_global_rows_distinct (A : PrefixDiagram Row Colour n m colour colourAt)
    (P C i : PTm 0) (j : Fin m)
    (hi : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i C)
    (marking : ([] : List (Fm PTm 0)) ⊢[PRAAx] markedRowsValid (sourceDiagramCode A) P (num m) C)
    (selectors : ([] : List (Fm PTm 0)) ⊢[PRAAx] distinct (entry (entry P i) (num j.val))
      (height (entry (sourceDiagramCode A) (num j.val)))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] distinct
      (entry (markedSourceRows (sourceDiagramCode A) P (sourceFibreRows A) (num m) i) (num j.val))
      (height (entry (sourceDiagramCode A) (num j.val))) :=
  marked_source_rows_distinct _ P _ (num m) C i (num j.val) hi (num_lt j.isLt)
    marking (source_fibre_distinct A j) selectors

/-- Assemble the structural layout at the finite original diagram.
The remaining inputs describe the profile heights, distinct local
selectors, and which factor contains the shared removed row. -/
theorem source_marking_row_layout (A : PrefixDiagram Row Colour n m colour colourAt)
    (P C i p w u : PTm 0)
    (hi : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i C)
    (marking : ([] : List (Fm PTm 0)) ⊢[PRAAx] markedRowsValid (sourceDiagramCode A) P (num m) C)
    (width : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount p ≐ num m)
    (heights : ∀ j : Fin m, ([] : List (Fm PTm 0)) ⊢[PRAAx]
      height (entry (sourceDiagramCode A) (num j.val)) ≐ heightAt p (num j.val))
    (selectors : ∀ j : Fin m, ([] : List (Fm PTm 0)) ⊢[PRAAx] distinct (entry (entry P i) (num j.val))
      (height (entry (sourceDiagramCode A) (num j.val))))
    (membership : ∀ j : Fin m,
      let x := num j.val
      let R := entry (markedSourceRows (sourceDiagramCode A) P (sourceFibreRows A) (num m) i) x
      ([] : List (Fm PTm 0)) ⊢[PRAAx]
        (((removed p w x ≐ zero) ⟶ rowAbsent R (heightAt p x) u) ⋏
          ((removed p w x ≐ one) ⟶ entry R (shorterHeight p w x) ≐ u))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      sourceRowLayout (entry (diagramPolynomials (sourceDiagramCode A) P (num m) C) i)
        (markedSourceRows (sourceDiagramCode A) P (sourceFibreRows A) (num m) i) p w u := by
  let D := sourceDiagramCode A
  let F := entry (diagramPolynomials D P (num m) C) i
  let R := markedSourceRows D P (sourceFibreRows A) (num m) i
  refine source_row_layout_from_numerals F R p w u m width ?_
  intro j
  let x : PTm 0 := num j.val
  let E := fstT (entry F x)
  let U := entry R x
  let h := height (entry D x)
  let H := heightAt p x
  have shape := (marked_column_height (Γ := []) D P (num m) C i x hi (num_lt j.isLt)).eqTrans (heights j)
  have paired := source_marking_paired_prefix A P C i j hi marking
  have unique := source_marking_global_rows_distinct A P C i j hi marking (selectors j)
  let φ : Fm PTm 3 := pairedPrefix (var 0) (var 1) (var 2) ⋏ distinct (var 1) (var 2)
  let before : Fin 3 → PTm 0 := ![E, U, h]
  let after : Fin 3 → PTm 0 := ![E, U, H]
  have same (k : Fin 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] before k ≐ after k := by
    fin_cases k
    · exact .eqRefl _
    · exact .eqRefl _
    · exact heights j
  have old : ([] : List (Fm PTm 0)) ⊢[PRAAx] φ.subst before := by
    simpa only [φ, before, Fm.subst_and, subst_pairedPrefix, subst_distinct, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] using paired.andI unique
  have new : ([] : List (Fm PTm 0)) ⊢[PRAAx] pairedPrefix E U H ⋏ distinct U H := by
    simpa only [φ, after, Fm.subst_and, subst_pairedPrefix, subst_distinct, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] using Prf.eqSubst φ before after same old
  exact shape.andI (new.andE₁.andI (new.andE₂.andI (membership j)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramPairedRows
