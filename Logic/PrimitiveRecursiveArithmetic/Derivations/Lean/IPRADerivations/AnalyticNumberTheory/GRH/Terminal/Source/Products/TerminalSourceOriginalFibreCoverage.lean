import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceColourCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceComputedMarkingLayout

/-!
# Static shape and colour-fibre certificates of the original diagram

Certify each original colour fibre once, independently of the words
emitted by the recursive table. The certified profile connects the
original fibre equivalences to the packed natural colour codes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalFibreCoverage

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedDecision (cases_num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open TerminalBorderingColumns (columnCount heightAt subst_heightAt)
open TerminalFillingProductAction (dimension height subst_dimension subst_height fillingValid subst_fillingValid)
open TerminalFillingMarkedPairedRows (originalSourcePairs subst_originalSourcePairs)
open TerminalRecursiveSourceFamily (value rowColour columnColour)
open TerminalSourceFamilyShapeReading (packedShape packedHeight packed_columns packed_row_colours packed_column_colours packed_height_bound)
open TerminalSourceFamilyTable (columns rowColours columnColours familyAt subst_rowColours subst_columnColours)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_dimension_at)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily)
open TerminalSourceDiagramPairedRows (sourceFibreRows source_fibre_row_at original_source_pairs)
open TerminalSourceDiagramValidity (prove_source_code_valid)
open TerminalSourceComputedMarkingLayout (computedMarkingProfile computed_marking_height computed_marking_column_count)
open TerminalSourceRawFibreMarking (fibreRepresentative subst_fibreRepresentative fibre_representative_of_entry)
open TerminalSourceRawFibreCoverage (rawFibreCoverage)
open TerminalSourceRawBranchLayout (tableDiagramShape)
open TerminalSourceColourCoverage (columnFibreComplete subst_columnFibreComplete sourceFibreComplete raw_fibre_coverage_of_complete)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

private theorem closed_bounded_all (d : PTm 0) (l : ℕ) (F : Fm PTm 1)
    (width : ([] : List (Fm PTm 0)) ⊢[PRAAx] d ≐ num l)
    (cases : ∀ j : Fin l, ([] : List (Fm PTm 0)) ⊢[PRAAx] F.subst (Syn.inst (num j.val))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶ F) := by
  refine .allI (.impI ?_)
  let x : PTm 1 := var 0
  let Δ : List (Fm PTm 1) := [lt x (Syn.shift d)]
  have width' : Δ ⊢[PRAAx] Syn.shift d ≐ num l := by
    have lift : Δ ⊢[PRAAx] (d ≐ num l).shift := width.shift.wk
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_num] using lift
  have bound : Δ ⊢[PRAAx] lt x (num l) := lt_congr (.eqRefl _) width' Prf.hyp0
  refine cases_num l (le_of_lt bound) ?_
  intro j hj
  refine .impI ?_
  let Ξ := (x ≐ num j) :: Δ
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · have old : Ξ ⊢[PRAAx] (F.subst (Syn.inst (num j : PTm 0))).shift := (cases ⟨j, hj⟩).shift.wk.wk
    let atNum : Fin 1 → PTm 1 := fun _ => num j
    have liftFormula :
        (F.subst (Syn.inst (num j : PTm 0))).shift = F.subst atNum := by
      simp only [Fm.shift, Fm.subst_subst]
      congr 1
      funext a
      fin_cases a
      change Syn.subst (fun i : Fin 0 => (var i.succ : PTm 1)) (num j : PTm 0) = (num j : PTm 1)
      simp only [PTm.subst_num]
    have compare (a : Fin 1) : Ξ ⊢[PRAAx] atNum a ≐ var a := by
      fin_cases a
      exact Prf.hyp0.eqSymm
    exact Fm.subst_id F ▸ Prf.eqSubst F atNum var compare (liftFormula ▸ old)
  · exact .botE _ (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) bound.wk))

private theorem colour_test_gives_representative (B : CertifiedProfile A) (j : Fin B.shape.columns) (a : Fin n) :
    let S := packedShape B.shape
    let D := sourceDiagramCode A
    let U := sourceFibreRows A
    let x := num j.val
    let g := num a.val
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (entry (rowColours S) g ≐ entry (columnColours S) x) ⟶
        fibreRepresentative (entry U x) (dimension (entry D x)) g := by
  intro S D U x g
  let j' := j.cast B.columns_eq
  let L := entry (rowColours S) g
  let R := entry (columnColours S) x
  by_cases colourEq : rowColour B.shape a.val = columnColour B.shape j.val
  · let row : {x // colour x = colourAt j'} := ⟨A.enumeration.symm a, (B.fibre_test j a).1 colourEq⟩
    let q := (A.fibre j').symm row
    have hq : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num q.val) (dimension (entry D x)) :=
      lt_congr (.eqRefl _) (coded_dimension_at A j').eqSymm (num_lt q.isLt)
    have source : (A.enumeration (A.fibre j' q).val).val = a.val := by
      rw [(A.fibre j').apply_symm_apply row]
      exact congrArg Fin.val (A.enumeration.apply_symm_apply a)
    have same : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (entry U x) (num q.val) ≐ g := by
      have rowProof := source_fibre_row_at A j' q
      rw [source] at rowProof
      exact rowProof
    exact .impI (fibre_representative_of_entry (entry U x) (dimension (entry D x)) g (num q.val) hq same).wk
  · have left : value L = rowColour B.shape a.val :=
      StandardArithmetic.eval_eq Assignment (entry_congr (packed_row_colours B.shape) (.eqRefl g))
    have right : value R = columnColour B.shape j.val :=
      StandardArithmetic.eval_eq Assignment (entry_congr (packed_column_colours B.shape) (.eqRefl x))
    let P : BFm 0 := .not (.eq L R)
    have falseEq : naturalTerms.Holds (formula P) Assignment := by
      change value L = value R → False
      exact fun h => colourEq (left.symm.trans (h.trans right))
    have empty : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := by
      funext i
      exact i.elim0
    have unequal : ([] : List (Fm PTm 0)) ⊢[PRAAx] neg (L ≐ R) := by
      change ([] : List (Fm PTm 0)) ⊢[PRAAx] formula P
      simpa only [empty, Fm.subst_id] using prove_bounded_at_numerals P Assignment falseEq
    exact .impI (.botE _ (.impE unequal.wk Prf.hyp0))

private theorem original_column_fibre_complete (B : CertifiedProfile A) (j : Fin B.shape.columns) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] columnFibreComplete (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num n) (num j.val) := by
  unfold columnFibreComplete
  let S := packedShape B.shape
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let x : PTm 0 := num j.val
  let F : Fm PTm 1 :=
    (entry (Syn.shift (rowColours S)) (var 0) ≐ Syn.shift (entry (columnColours S) x)) ⟶
      fibreRepresentative (Syn.shift (entry U x)) (Syn.shift (dimension (entry D x))) (var 0)
  refine closed_bounded_all (num n) n F (.eqRefl _) ?_
  intro a
  ipra_simpa_inst [F, Fm.subst_imp, Fm.subst_eq, subst_entry, subst_fibreRepresentative] using
    colour_test_gives_representative B j a

/-- The actual original fibre equivalences certify completeness of
the packed colour alphabet, once per input diagram. -/
theorem original_source_fibre_complete (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceFibreComplete (sourceDiagramCode A) (sourceFibreRows A)
      (packedShape B.shape) (num n) := by
  unfold sourceFibreComplete
  let S := packedShape B.shape
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let F : Fm PTm 1 := columnFibreComplete (Syn.shift D) (Syn.shift U) (Syn.shift S) (Syn.shift (num n : PTm 0)) (var 0)
  refine closed_bounded_all (columns S) B.shape.columns F (packed_columns B.shape) ?_
  intro j
  ipra_simpa_inst [F, subst_columnFibreComplete] using original_column_fibre_complete B j

/-- The exact original labels and height alignment for the computed profile. -/
theorem original_table_diagram_shape (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] tableDiagramShape (sourceDiagramCode A) (sourceFibreRows A) (computedMarkingProfile B r) := by
  unfold tableDiagramShape
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let p := computedMarkingProfile B r
  let F : Fm PTm 1 :=
    originalSourcePairs (Syn.shift D) (Syn.shift U) (var 0) ⋏
      (height (entry (Syn.shift D) (var 0)) ≐ heightAt (Syn.shift p) (var 0))
  have shape : ([] : List (Fm PTm 0)) ⊢[PRAAx] .all (lt (var 0) (Syn.shift (columnCount p)) ⟶ F) := by
    refine closed_bounded_all (columnCount p) m F (computed_marking_column_count B r) ?_
    intro j
    ipra_simpa_inst [F, Fm.subst_and, Fm.subst_eq, subst_originalSourcePairs, subst_height, subst_entry, subst_heightAt] using
      (original_source_pairs A j).andI (computed_marking_height B r j)
  simpa only [p, F, Syn.shift, TerminalBorderingColumns.subst_columnCount] using shape

/-- Original diagram validity at the width read from the actual profile. -/
theorem original_filling_valid_at_table_profile (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] fillingValid (sourceDiagramCode A) (columnCount (computedMarkingProfile B r)) := by
  let F : Fm PTm 1 := fillingValid (Syn.shift (sourceDiagramCode A)) (var 0)
  have old : ([] : List (Fm PTm 0)) ⊢[PRAAx] F.subst (Syn.inst (num m)) := by
    ipra_simpa_inst [F, subst_fillingValid] using prove_source_code_valid A
  have same (a : Fin 1) : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      Syn.inst (num m) a ≐ Syn.inst (columnCount (computedMarkingProfile B r)) a := by
    fin_cases a
    exact (computed_marking_column_count B r).eqSymm
  ipra_simpa_inst [F, subst_fillingValid] using Prf.eqSubst F _ _ same old

/-- The compiled full-size table of the original diagram has the raw
marking coverage guard, independently of any individual output word. -/
theorem original_source_raw_fibre_coverage (B : CertifiedProfile A) (r : ℕ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] rawFibreCoverage (sourceDiagramCode A) (sourceFibreRows A)
      (computedFamily B) (columnCount (computedMarkingProfile B r)) :=
  raw_fibre_coverage_of_complete (sourceDiagramCode A) (sourceFibreRows A) (packedShape B.shape) (num r)
    (packedHeight B.shape B.heights) (num n) (original_table_diagram_shape B r)
    (original_source_fibre_complete B) (packed_height_bound B.shape B.heights B.valid.1)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalFibreCoverage
