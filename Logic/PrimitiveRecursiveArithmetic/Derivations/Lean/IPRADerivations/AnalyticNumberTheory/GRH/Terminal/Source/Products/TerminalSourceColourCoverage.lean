import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawBranchLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowColours

/-!
# Derive raw marking coverage from the original colour fibres

At a live slot, the table supplies both the global row bound and the
source column colour. Completeness of the original fibre then supplies
the witness required by bounded lookup.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceColourCoverage

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalBorderingColumns (columnCount heightAt input_column_count input_height_at subst_columnCount)
open TerminalFillingProductAction (height dimension subst_height subst_dimension)
open TerminalSourceFamilyTable (tableSize columns rowColours columnColours profile familyAt
  subst_tableSize subst_profile subst_columns subst_rowColours subst_columnColours)
open TerminalSourceFamilyRowBounds (tableRowHeight table_rows_below table_rows_below_at subst_familyAt)
open TerminalSourceFamilyRowColours (table_rows_have_colour table_rows_have_colour_at)
open TerminalSourceRawFibreMarking (fibreRepresentative subst_fibreRepresentative)
open TerminalSourceRawFibreCoverage (rawFibreCoverage fibreWordCoverage fibreColumnCoverage)
open TerminalSourceRawBranchLayout (tableDiagramShape table_diagram_shape_at subst_tableDiagramShape)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every global row in the given alphabet and column colour has a
representative in this original fibre. -/
def columnFibreComplete (D U S q j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    (entry (Syn.shift (rowColours S)) (var 0) ≐ Syn.shift (entry (columnColours S) j)) ⟶
    fibreRepresentative (Syn.shift (entry U j)) (Syn.shift (dimension (entry D j))) (var 0))

/-- The original fibres cover all rows with the matching colour. -/
def sourceFibreComplete (D U S q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶
    columnFibreComplete (Syn.shift D) (Syn.shift U) (Syn.shift S) (Syn.shift q) (var 0))

ipra_subst columnFibreComplete [subst_up_shift', subst_lt, subst_entry, subst_rowColours, subst_columnColours,
  subst_dimension, subst_fibreRepresentative]
ipra_subst sourceFibreComplete [subst_up_shift', subst_lt, subst_columns, subst_columnFibreComplete]

theorem source_fibre_complete_at (D U S q j g : PTm n) (complete : Γ ⊢[PRAAx] sourceFibreComplete D U S q)
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (hg : Γ ⊢[PRAAx] lt g q)
    (colour : Γ ⊢[PRAAx] entry (rowColours S) g ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] fibreRepresentative (entry U j) (dimension (entry D j)) g := by
  unfold sourceFibreComplete at complete
  have col : Γ ⊢[PRAAx] columnFibreComplete D U S q j :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_columnFibreComplete] using complete.allE j) hj
  unfold columnFibreComplete at col
  have gate : Γ ⊢[PRAAx] lt g q ⟶ (entry (rowColours S) g ≐ entry (columnColours S) j) ⟶
      fibreRepresentative (entry U j) (dimension (entry D j)) g := by
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_fibreRepresentative] using col.allE g
  exact .impE (.impE gate hg) colour

/-- A live emitted row has a representative by the uniform colour
and row-bound theorems for the actual source table. The profile row
argument need not be the stage of the emitted word. -/
theorem table_fibre_representative_at (D U S r c q i j a : PTm n)
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c)) (complete : Γ ⊢[PRAAx] sourceFibreComplete D U S q)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (hi : Γ ⊢[PRAAx] lt i (length (familyAt S q c)))
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c)))
    (ha : Γ ⊢[PRAAx] lt a (height (entry D j))) :
    Γ ⊢[PRAAx] fibreRepresentative (entry U j) (dimension (entry D j)) (entry (entry (entry (familyAt S q c) i) j) a) := by
  let p := profile S r c
  let g := entry (entry (entry (familyAt S q c) i) j) a
  have hp := (table_diagram_shape_at D U p j shape hj).andE₂
  have read : Γ ⊢[PRAAx] heightAt p j ≐ tableRowHeight S c j := input_height_at _ _ _ _ _ _
  have live := lt_congr (.eqRefl _) (hp.eqTrans read) ha
  have col : Γ ⊢[PRAAx] lt j (columns S) := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  have below := table_rows_below_at S q c i j a (table_rows_below S q) hc hi col live
  have colour := table_rows_have_colour_at S q c i j a (table_rows_have_colour S q) hc hi col live
  exact source_fibre_complete_at D U S q j g complete col below colour

/-- The raw marking needs no per-word row agreement from the standard
model once the original colour fibres are complete. -/
theorem raw_fibre_coverage_of_complete (D U S r c q : PTm n)
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (complete : Γ ⊢[PRAAx] sourceFibreComplete D U S q) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) :
    Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S q c) (columnCount (profile S r c)) := by
  let p := profile S r c
  let F := familyAt S q c
  unfold rawFibreCoverage fibreWordCoverage fibreColumnCoverage
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  let D' := Syn.shift (Syn.shift (Syn.shift D))
  let U' := Syn.shift (Syn.shift (Syn.shift U))
  let S' := Syn.shift (Syn.shift (Syn.shift S))
  let r' := Syn.shift (Syn.shift (Syn.shift r))
  let c' := Syn.shift (Syn.shift (Syn.shift c))
  let q' := Syn.shift (Syn.shift (Syn.shift q))
  let p' := profile S' r' c'
  let i : PTm (n+3) := var 2
  let j : PTm (n+3) := var 1
  let a : PTm (n+3) := var 0
  let Δ := lt a (height (entry D' j)) :: lt j (columnCount p') :: lt i (length (familyAt S' q' c')) ::
    ((Γ.map Fm.shift).map Fm.shift).map Fm.shift
  have Γeq : Δ =
      lt a (Syn.shift (height (entry (Syn.shift (Syn.shift D)) (var 0)))) ::
        (lt (var 0) (Syn.shift (Syn.shift (columnCount p))) ::
          (lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift).map Fm.shift).map Fm.shift := by
    simp only [Δ, D', S', p', q', r', c', p, F, i, j, a, List.map_cons, Fm.shift, Syn.shift,
      subst_length, subst_lt, subst_profile, subst_columnCount, subst_familyAt, subst_height, subst_entry, Syn.subst_var]
    rfl
  have shape' : Δ ⊢[PRAAx] tableDiagramShape D' U' p' := by
    have h : Δ ⊢[PRAAx] (tableDiagramShape D U p).shift.shift.shift := by
      rw [Γeq]
      exact shape.shift.wk.shift.wk.shift.wk
    simpa only [D', U', S', r', c', p, p', Fm.shift, Syn.shift, subst_tableDiagramShape, subst_profile] using h
  have complete' : Δ ⊢[PRAAx] sourceFibreComplete D' U' S' q' := by
    have h : Δ ⊢[PRAAx] (sourceFibreComplete D U S q).shift.shift.shift := by
      rw [Γeq]
      exact complete.shift.wk.shift.wk.shift.wk
    simpa only [D', U', S', q', Fm.shift, Syn.shift, subst_sourceFibreComplete] using h
  have hc' : Δ ⊢[PRAAx] lt c' (tableSize S') := by
    have h : Δ ⊢[PRAAx] (lt c (tableSize S)).shift.shift.shift := by
      rw [Γeq]
      exact hc.shift.wk.shift.wk.shift.wk
    simpa only [S', c', Fm.shift, Syn.shift, subst_lt, subst_tableSize] using h
  have read := table_fibre_representative_at D' U' S' r' c' q' i j a shape' complete' hc'
    Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  rw [← Γeq]
  simp only [Syn.shift, subst_entry, subst_familyAt, subst_dimension, Syn.subst_var]
  exact read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceColourCoverage
