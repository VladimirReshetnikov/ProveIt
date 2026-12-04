import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramComputedBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramPairedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowsOrdered

/-!
# The actual computed marking supplies the profile heights and distinct rows

Read the heights of the certified profile used by the computed table.
For the fixed marking ordinals, reflect distinctness of the actual
selectors, using the strict order of the compiled source rows. Only the shared-row membership data remains in the
structural layout certificate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingLayout

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_height_at)
open TerminalSourceDiagramLayout (CodeColumns sourceColumn)
open TerminalSourceDiagramProducts (prefixFillingEquiv prefixFillingEquiv_apply)
open TerminalSourceDiagramBasis (codedPrefixFamily)
open TerminalSourceDiagramComputedRows (CertifiedProfile read_decoded_computed_row)
open TerminalSourceDiagramComputedBasis (computedCodes computedIndices computedPrefixBasis computedPrefixMarking
  computed_prefix_marking_valid computed_prefix_marking_fibre_at)
open TerminalRecursiveSourceFamily (sourceProfile heightAtCode rowAt)
open TerminalSourceFamilyRowsOrdered (compiled_family_rows_ordered)
open TerminalSourceFamilyShapeReading (packedShape packedHeight table_source_profile)
open TerminalSourceFamilyTable (profile)
open TerminalBorderingColumns (columnCount heightAt input_column_count input_height_at shorterHeight removed)
open TerminalFillingMarkingReading (Height)
open TerminalFillingProductAction (height)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalDiagramRadix (markedRowsValidSyntax formula_markedRowsValid)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalSourceDiagramPairedRows (sourceFibreRows distinct_of_injective_readback source_marking_row_layout)
open TerminalFillingRowProjection (rowAbsent)
open TerminalFillingSourceRowProjection (sourceRowLayout)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

noncomputable section

/-- The actual profile read from the computed family's packed inputs
at the chosen eliminated row. -/
def computedMarkingProfile (B : CertifiedProfile A) (r : ℕ) : PTm 0 :=
  profile (packedShape B.shape) (num r) (packedHeight B.shape B.heights)

private theorem empty_subst : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := by
  funext i
  exact i.elim0

theorem computed_marking_column_count (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount (computedMarkingProfile B r) ≐ num m := by
  have p := table_source_profile B.shape r B.heights B.valid
  have read : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount (computedMarkingProfile B r) ≐
      columnCount (sourceProfile B.shape r B.heights) := by
    ipra_congr (columnCount (var 0) : PTm 1) with [p] using [computedMarkingProfile]
  have size : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount (sourceProfile B.shape r B.heights) ≐
      num B.shape.columns :=
    input_column_count B.shape.columnColours B.heights (entry B.shape.rowColours (num r))
      (num B.shape.columns) (num B.shape.horizon)
  have width : (num B.shape.columns : PTm 0) = num m := congrArg num B.columns_eq
  rw [width] at size
  exact read.eqTrans size

/-- The height of the table's actual profile equals the original
source column height. -/
theorem computed_marking_height (B : CertifiedProfile A) (r : ℕ) (j : Fin m) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      height (entry (sourceDiagramCode A) (num j.val)) ≐ heightAt (computedMarkingProfile B r) (num j.val) := by
  let j' := j.cast B.columns_eq.symm
  have same : j'.cast B.columns_eq = j := Fin.ext rfl
  have heightValue : termValue (entry B.heights (num j.val)) Assignment = A.heights j := by
    have h := B.height_eq j'
    rw [same] at h
    exact h
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry B.heights (num j.val) ≐ num (A.heights j) := by
    have h := prove_eq_at_numerals (entry B.heights (num j.val)) (num (A.heights j)) Assignment
      (heightValue.trans (eval_numeral _ _).symm)
    simpa only [empty_subst, Syn.subst_id] using h
  have p := table_source_profile B.shape r B.heights B.valid
  have read : ([] : List (Fm PTm 0)) ⊢[PRAAx] heightAt (computedMarkingProfile B r) (num j.val) ≐
      heightAt (sourceProfile B.shape r B.heights) (num j.val) := by
    ipra_congr (heightAt (var 0) (var 1) : PTm 2) with [p, .eqRefl (num j.val)] using [computedMarkingProfile]
  exact (coded_height_at A j).eqTrans ((read.eqTrans ((input_height_at _ _ _ _ _ _).eqTrans proof)).eqSymm)

/-- The actual computed marking's row-range guard, reflected at the
fixed source diagram and numerical marking count. -/
theorem computed_marking_rows_valid (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] markedRowsValid (sourceDiagramCode A) (computedPrefixMarking B)
      (num m) (num (computedCodes B).card) := by
  let S := markedRowsValidSyntax (sourceDiagramCode A) (computedPrefixMarking B) (num m) (num (computedCodes B).card)
  have h : naturalTerms.Holds (formula S) Assignment := by
    simpa only [S, formula_markedRowsValid] using computed_prefix_marking_valid B
  simpa only [S, empty_subst, Fm.subst_id, formula_markedRowsValid] using prove_bounded_at_numerals S Assignment h

/-- Row injectivity of the marked source columns follows directly
from the order of the compiled words. -/
theorem computed_prefix_column_injective (B : CertifiedProfile A) (i : Fin (computedCodes B).card)
    (j : Fin m) : Function.Injective (computedPrefixBasis B i j) := by
  let j' := j.cast B.columns_eq.symm
  let v := computedIndices B i
  have heights : heightAtCode B.heights j'.val = A.heights j :=
    B.height_eq j'
  let slot (a : Fin (A.heights j)) := a.cast heights.symm
  have read (a : Fin (A.heights j)) :
      rowAt (num v.val) j'.val (slot a).val = (A.enumeration (computedPrefixBasis B i j a).val).val :=
    read_decoded_computed_row B v j' (slot a)
  have ordered := compiled_family_rows_ordered B.shape n B.heights v.val B.valid v.property j'
  intro a b same
  have sameRow := congrArg (fun u : {a // colour a = colourAt j} => (A.enumeration u.val).val) same
  have sameSlot := ordered.injective ((read a).trans (sameRow.trans (read b).symm))
  exact Fin.ext (congrArg (fun a : Fin (heightAtCode B.heights j'.val) => a.val) sameSlot)

/-- The local fibres of the actual numerical marking have distinct
selectors, by bounded reflection of the original global row order. -/
theorem computed_marking_selectors_distinct (B : CertifiedProfile A) (i : Fin (computedCodes B).card)
    (j : Fin m) : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      distinct (entry (entry (computedPrefixMarking B) (num i.val)) (num j.val))
        (height (entry (sourceDiagramCode A) (num j.val))) := by
  apply distinct_of_injective_readback
  let i' : Fin (termValue (num (computedCodes B).card) Assignment) := i.cast (eval_numeral _ _).symm
  let j' : CodeColumns m := j.cast (eval_numeral _ _).symm
  let h := height (entry (sourceDiagramCode A) (num j.val))
  let S := entry (entry (computedPrefixMarking B) (num i.val)) (num j.val)
  let F := codedPrefixFamily A (computedPrefixBasis B) i' j'
  have read (r : Fin (termValue h Assignment)) :
      termValue (entry S (num r.val)) Assignment =
        ((A.fibre (sourceColumn j')).symm (F r)).val :=
    (StandardArithmetic.eval_eq Assignment (computed_prefix_marking_fibre_at B i' j' r)).trans (eval_numeral _ _)
  intro a b equal
  have codeEq := Fin.ext ((read a).symm.trans (equal.trans (read b)))
  have sourceEq := (A.fibre (sourceColumn j')).symm.injective codeEq
  change prefixFillingEquiv A (computedPrefixBasis B (i'.cast (eval_numeral _ _))) j' a =
    prefixFillingEquiv A (computedPrefixBasis B (i'.cast (eval_numeral _ _))) j' b at sourceEq
  rw [prefixFillingEquiv_apply, prefixFillingEquiv_apply] at sourceEq
  have slot := computed_prefix_column_injective B (i'.cast (eval_numeral _ _)) (sourceColumn j') sourceEq
  exact Fin.ext (congrArg (fun a : Fin (A.heights (sourceColumn j')) => a.val) slot)

/-- The actual computed marking has the structural layout at the
actual table profile once the removed-row membership is supplied. -/
theorem computed_marking_row_layout (B : CertifiedProfile A) (r : ℕ) (w u : PTm 0)
    (i : Fin (computedCodes B).card)
    (membership : ∀ j : Fin m,
      let p := computedMarkingProfile B r
      let x := num j.val
      let R := entry (markedSourceRows (sourceDiagramCode A) (computedPrefixMarking B)
        (sourceFibreRows A) (num m) (num i.val)) x
      ([] : List (Fm PTm 0)) ⊢[PRAAx]
        (((removed p w x ≐ zero) ⟶ rowAbsent R (heightAt p x) u) ⋏
          ((removed p w x ≐ one) ⟶ entry R (shorterHeight p w x) ≐ u))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceRowLayout
      (entry (diagramPolynomials (sourceDiagramCode A) (computedPrefixMarking B) (num m)
        (num (computedCodes B).card)) (num i.val))
      (markedSourceRows (sourceDiagramCode A) (computedPrefixMarking B) (sourceFibreRows A) (num m) (num i.val))
      (computedMarkingProfile B r) w u :=
  source_marking_row_layout A (computedPrefixMarking B) (num (computedCodes B).card) (num i.val)
    (computedMarkingProfile B r) w u (num_lt i.isLt) (computed_marking_rows_valid B)
    (computed_marking_column_count B r) (computed_marking_height B r) (computed_marking_selectors_distinct B i)
    membership

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingLayout
