import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceOriginalFibreCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawBranchTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramComputedSearch

/-!
# Trace laws for the original diagram at every live raw member

The original diagram supplies the static certificates. Both the
selected raw table index and the coefficient degree remain object
variables in the resulting iPRA derivation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalRawTrace

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalFillingProductAction (fillingValid subst_fillingValid)
open TerminalSourceDiagram (PrefixDiagram sourceDiagramCode)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily)
open TerminalSourceDiagramComputedSearch (originalCertifiedProfile)
open TerminalSourceDiagramPairedRows (sourceFibreRows)
open TerminalSourceComputedMarkingLayout (computedMarkingProfile)
open TerminalSourceFamilyShapeReading (packedShape packedHeight packed_height_bound)
open TerminalSourceFamilyTable (tableSize profile familyAt subst_tableSize subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceOriginalFibreCoverage (original_source_raw_fibre_coverage original_table_diagram_shape
  original_filling_valid_at_table_profile)
open TerminalSourceRawFibreCoverage (rawFibreCoverage subst_rawFibreCoverage)
open TerminalSourceRawBranchLayout (tableDiagramShape subst_tableDiagramShape)
open TerminalSourceRawBranchTrace (rawBranchTraceLawsAt raw_branch_trace_laws_at)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n m : ℕ} {Row Colour : Type} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour (n+1) m colour colourAt}

/-- At every live raw table index and every degree, the trace laws
refer to the actual source diagram, marking and decoded branch. -/
def originalRawTrace (B : CertifiedProfile A) : Fm PTm 0 :=
  let D := Syn.shift (Syn.shift (sourceDiagramCode A))
  let U := Syn.shift (Syn.shift (sourceFibreRows A))
  let S := Syn.shift (Syn.shift (packedShape B.shape))
  let c := Syn.shift (Syn.shift (packedHeight B.shape B.heights))
  .all (lt (var 0) (Syn.shift (length (computedFamily B))) ⟶
    .all (rawBranchTraceLawsAt D U S (num n) c (var 1) (var 0)))

theorem original_raw_trace (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawTrace B := by
  unfold originalRawTrace
  refine .allI (.impI (.allI ?_))
  let D := sourceDiagramCode A
  let U := sourceFibreRows A
  let S := packedShape B.shape
  let c := packedHeight B.shape B.heights
  let D' := Syn.shift (Syn.shift D)
  let U' := Syn.shift (Syn.shift U)
  let S' := Syn.shift (Syn.shift S)
  let c' := Syn.shift (Syn.shift c)
  let r' : PTm 2 := num n
  let p' := profile S' r' c'
  let Δ : List (Fm PTm 2) := [(lt (var 0) (Syn.shift (length (computedFamily B)))).shift]
  have hc : Δ ⊢[PRAAx] lt c' (tableSize S') := by
    have h : Δ ⊢[PRAAx] (lt c (tableSize S)).shift.shift :=
      (packed_height_bound B.shape B.heights B.valid.1).shift.shift.wk
    simpa only [c', S', Fm.shift, Syn.shift, subst_lt, subst_tableSize] using h
  have hi : Δ ⊢[PRAAx] lt (var 1) (length (familyAt S' (succ r') c')) := by
    have h : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (length (computedFamily B)))).shift := Prf.hyp0
    simp only [S', r', c', S, c, Fm.shift, Syn.shift, subst_lt, subst_length, computedFamily, subst_familyAt,
      PTm.subst_num, Syn.subst_var, Fin.succ_zero_eq_one] at h ⊢
    exact h
  have valid : Δ ⊢[PRAAx] fillingValid D' (columnCount p') := by
    have h : Δ ⊢[PRAAx] (fillingValid D (columnCount (computedMarkingProfile B n))).shift.shift :=
      (original_filling_valid_at_table_profile B n).shift.shift.wk
    simpa only [D', S', r', c', p', S, c, Fm.shift, Syn.shift, subst_fillingValid, TerminalBorderingColumns.subst_columnCount,
      computedMarkingProfile, subst_profile, PTm.subst_num] using h
  have shape : Δ ⊢[PRAAx] tableDiagramShape D' U' p' := by
    have h : Δ ⊢[PRAAx] (tableDiagramShape D U (computedMarkingProfile B n)).shift.shift :=
      (original_table_diagram_shape B n).shift.shift.wk
    simpa only [D', U', S', r', c', p', S, c, Fm.shift, Syn.shift, subst_tableDiagramShape,
      computedMarkingProfile, subst_profile, PTm.subst_num] using h
  have coverage : Δ ⊢[PRAAx] rawFibreCoverage D' U' (familyAt S' (succ r') c') (columnCount p') := by
    have h : Δ ⊢[PRAAx] (rawFibreCoverage D U (computedFamily B) (columnCount (computedMarkingProfile B n))).shift.shift :=
      (original_source_raw_fibre_coverage B n).shift.shift.wk
    simp only [D', U', S', r', c', p', S, c, Fm.shift, Syn.shift, subst_rawFibreCoverage, subst_familyAt,
      computedFamily, TerminalBorderingColumns.subst_columnCount, computedMarkingProfile, subst_profile, PTm.subst_num] at h ⊢
    exact h
  exact raw_branch_trace_laws_at D' U' S' r' c' (var 1) (var 0) hc hi valid shape coverage

/-- The original diagram alone gives the object trace laws, with the
canonical bounded source profile chosen from the diagram. -/
theorem original_prefix_diagram_raw_trace (A : PrefixDiagram Row Colour (n+1) m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawTrace (originalCertifiedProfile A) :=
  original_raw_trace (originalCertifiedProfile A)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalRawTrace
