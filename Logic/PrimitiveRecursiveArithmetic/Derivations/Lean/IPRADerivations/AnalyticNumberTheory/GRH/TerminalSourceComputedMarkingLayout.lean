import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedBasis
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceDiagramPairedRows

/-!
# The actual computed marking supplies the profile heights and distinct rows

Read the heights of the certified profile used by the computed table.
For the fixed marking ordinals, reflect distinctness of the actual
selectors, using the checked Lean independence of the computed
source family. Only the shared-row membership data remains in the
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
open TerminalSourceDiagramProducts (prefixMinorProduct prefixFillingEquiv prefixFillingEquiv_apply)
open TerminalSourceDiagramBasis (codedPrefixFamily)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceDiagramComputedBasis (computedCodes computedPrefixBasis computedPrefixMarking computed_prefix_basis
  computed_prefix_marking_valid computed_prefix_marking_fibre_at)
open TerminalRecursiveSourceFamily (sourceProfile heightAtCode)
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

open scoped Fm BigOperators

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

/-- Duplicate rows would make the selected factor determinant, and
therefore the whole indexed source product, zero. -/
theorem computed_prefix_column_injective (B : CertifiedProfile A) (i : Fin (computedCodes B).card)
    (j : Fin m) : Function.Injective (computedPrefixBasis B i j) := by
  classical
  intro a b same
  by_contra different
  let M : Matrix (Fin (A.heights j)) (Fin (A.heights j)) (MvPolynomial (Row × ℕ) ℤ) :=
    Matrix.of fun r c => MvPolynomial.X ((computedPrefixBasis B i j r).val, c.val)
  have sameRow : M a = M b := by
    funext c
    exact congrArg (fun v : {a // colour a = colourAt j} => MvPolynomial.X (R := ℤ) (v.val, c.val)) same
  have factorZero := Matrix.det_zero_of_row_eq different sameRow
  have productZero : prefixMinorProduct ℤ A (computedPrefixBasis B i) = 0 := by
    unfold prefixMinorProduct
    exact Finset.prod_eq_zero (Finset.mem_univ j) factorZero
  exact LinearIndependent.ne_zero i ((computed_prefix_basis B).1 ℤ) productZero

/-- The local fibres of the actual numerical marking have distinct
selectors. This fixed-numeral certificate uses the checked Lean
independence of the computed source products. -/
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
