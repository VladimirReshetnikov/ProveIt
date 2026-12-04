import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawFibreCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRemovedRow
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection

/-!
# Layout of a raw-order marking at an open computed branch

The source table provides distinct global rows and locates the restored
row. The raw-order marking supplies the same rows through the original
fibre map. The original diagram supplies the label pairing and matches
the actual profile heights.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchLayout

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at
  distinct distinctFrom subst_distinct distinct_at)
open TerminalBorderingColumns (columnCount heightAt input_column_count input_height_at subst_columnCount subst_heightAt)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalDiagramRadix (marked_column_height)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows originalSourcePairs
  subst_originalSourcePairs marked_source_paired_prefix)
open TerminalFillingProductAction (height subst_height fillingValid subst_fillingValid)
open TerminalFillingSourceRowProjection (factorLayout sourceRowLayout)
open TerminalInterlacingWords (interlacingWords subst_interlacingWords)
open TerminalSourceFamilyTable (tableSize profile columns horizon columnColours rowColours
  familyAt familyTable restoreRows childTable subst_tableSize subst_profile subst_familyTable subst_restoreRows subst_childTable)
open TerminalSourceHeightWords (decodedHeights)
open TerminalSourceFamilyBranchLookup (memberBranch subst_memberBranch)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_familyAt)
open TerminalSourceFamilyRowOrder (table_rows_distinct_at)
open TerminalSourceFamilyRemovedRow (family_at_succ_removed_row removed_row_of_equal_entries)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)
open TerminalSourceRawFibreCoverage (rawFibreCoverage subst_rawFibreCoverage raw_fibre_marking_valid
  raw_fibre_marked_entries_equal)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each original diagram column has the indicated source label pairs
and the height read from the actual table profile. -/
def tableDiagramShape (D U p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (columnCount (Syn.shift p)) ⟶
    (originalSourcePairs (Syn.shift D) (Syn.shift U) (var 0) ⋏
      (height (entry (Syn.shift D) (var 0)) ≐ heightAt (Syn.shift p) (var 0))))

ipra_subst tableDiagramShape [subst_up_shift', subst_lt, subst_columnCount, subst_originalSourcePairs,
  subst_height, subst_entry, subst_heightAt]

theorem table_diagram_shape_at (D U p j : PTm n) (shape : Γ ⊢[PRAAx] tableDiagramShape D U p)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] originalSourcePairs D U j ⋏ (height (entry D j) ≐ heightAt p j) := by
  unfold tableDiagramShape at shape
  exact .impE (by
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_columnCount,
      subst_originalSourcePairs, subst_height, subst_entry, subst_heightAt] using shape.allE j) hj

private theorem reindex_bound (h H : PTm n) (A : Fm PTm (n+1)) (eq : Γ ⊢[PRAAx] h ≐ H)
    (holds : Γ ⊢[PRAAx] A.subst (Syn.inst h)) : Γ ⊢[PRAAx] A.subst (Syn.inst H) := by
  refine Prf.eqSubst A (Syn.inst h) (Syn.inst H) ?_ holds
  intro a
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa only [Syn.inst_zero] using eq
  · simp only [Syn.inst_succ]
    exact .eqRefl _

private theorem distinct_of_matching_entries (R Q h : PTm n)
    (same : Γ ⊢[PRAAx] entriesEqual R Q h) (raw : Γ ⊢[PRAAx] distinct Q h) :
    Γ ⊢[PRAAx] distinct R h := by
  unfold distinct distinctFrom
  refine .allI (.impI (.allI (.impI ?_)))
  let Δ := lt (var 0) (var 1) :: (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift).map Fm.shift
  let R' := Syn.shift (Syn.shift R)
  let Q' := Syn.shift (Syn.shift Q)
  let h' := Syn.shift (Syn.shift h)
  have es : Δ ⊢[PRAAx] entriesEqual R' Q' h' := by
    simpa only [Δ, R', Q', h', Fm.shift, subst_entriesEqual, Syn.shift] using same.shift.wk.shift.wk
  have raw' : Δ ⊢[PRAAx] distinct Q' h' := by
    simpa only [Δ, Q', h', Fm.shift, subst_distinct, Syn.shift] using raw.shift.wk.shift.wk
  have hb : Δ ⊢[PRAAx] lt (var 1) h' := by
    simpa only [Δ, h', List.map_cons, Fm.shift, subst_lt, Syn.subst_var, Syn.shift, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] Fm.shift (lt (var 0) (Syn.shift h)))
  have ab : Δ ⊢[PRAAx] lt (var 0) (var 1) := Prf.hyp0
  have ea := entries_at _ _ _ (var 0) es (lt_of_lt_of_le ab (le_of_lt hb))
  have eb := entries_at _ _ _ (var 1) es hb
  have no := distinct_at _ _ (var 1) (var 0) raw' hb ab
  exact .impI (.impE no.wk (eb.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans ea.wk)))

/-- The exact interlacing word of the branch returned for a live
successor-family index. -/
def rawBranchWord (S r c i : PTm n) : PTm n :=
  let p := profile S r c
  entry (interlacingWords p) (memberBranch p (restoreRows S r) (childTable (familyTable S r) p) i)

ipra_subst rawBranchWord [subst_profile, subst_entry, subst_interlacingWords, subst_memberBranch, subst_restoreRows,
  subst_childTable, subst_familyTable]

private theorem raw_branch_factor_layout (D U S r c i j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columnCount (profile S r c)))
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (coverage : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let p := profile S r c
    let d := columnCount p
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    Γ ⊢[PRAAx] factorLayout (entry (diagramPolynomials D P d (length F)) i) (markedSourceRows D P U d i)
      p (rawBranchWord S r c i) r j := by
  intro p d F P
  let Q := entry (entry F i) j
  let R := entry (markedSourceRows D P U d i) j
  let E := fstT (entry (entry (diagramPolynomials D P d (length F)) i) j)
  let H := heightAt p j
  let h := height (entry D j)
  have hs := table_diagram_shape_at D U p j shape hj
  have align : Γ ⊢[PRAAx] h ≐ H := hs.andE₂
  have hTable : Γ ⊢[PRAAx] H ≐ tableRowHeight S c j :=
    input_height_at _ _ _ _ _ _
  have sourceJ : Γ ⊢[PRAAx] lt j (columns S) := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _) hj
  have validMarking := raw_fibre_marking_valid D U F d coverage
  have paired : Γ ⊢[PRAAx] pairedPrefix E R h :=
    marked_source_paired_prefix D P U d (length F) i j hi hj valid validMarking hs.andE₁
  have eqs : Γ ⊢[PRAAx] entriesEqual R Q h := raw_fibre_marked_entries_equal D U F d i j coverage hi hj
  let A : Fm PTm (n+1) := pairedPrefix (Syn.shift E) (Syn.shift R) (var 0) ⋏
    entriesEqual (Syn.shift R) (Syn.shift Q) (var 0)
  have atDiagram : Γ ⊢[PRAAx] A.subst (Syn.inst h) := by
    ipra_simpa_inst [A, Fm.subst_and, subst_pairedPrefix, subst_entriesEqual] using paired.andI eqs
  have same : Γ ⊢[PRAAx] pairedPrefix E R H ⋏ entriesEqual R Q H := by
    ipra_simpa_inst [A, Fm.subst_and, subst_pairedPrefix, subst_entriesEqual] using reindex_bound h H A align atDiagram
  have allDistinct := table_rows_distinct_at S (succ r) c i j hc hi sourceJ
  let B : Fm PTm (n+1) := distinct (Syn.shift Q) (var 0)
  have atRaw : Γ ⊢[PRAAx] B.subst (Syn.inst (tableRowHeight S c j)) := by
    ipra_simpa_inst [B, subst_distinct] using allDistinct
  have raw : Γ ⊢[PRAAx] distinct Q H := by
    ipra_simpa_inst [B, subst_distinct] using reindex_bound (tableRowHeight S c j) H B hTable.eqSymm atRaw
  have membership := removed_row_of_equal_entries R Q p (rawBranchWord S r c i) j r same.andE₂
    (family_at_succ_removed_row S r c i j hc hi sourceJ)
  exact ((marked_column_height D P d (length F) i j hi hj).eqTrans align).andI
    (same.andE₁.andI ((distinct_of_matching_entries R Q H same.andE₂ raw).andI membership))

/-- Uniform layout for the exact open-index marking and its PR
interlacing branch under the original diagram's shape and fibre
coverage certificates. -/
theorem raw_branch_layout (D U S r c i : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (coverage : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let p := profile S r c
    let d := columnCount p
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P d (length F)) i) (markedSourceRows D P U d i)
      p (rawBranchWord S r c i) r := by
  intro p d F P
  unfold sourceRowLayout
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let U' := Syn.shift U
  let S' := Syn.shift S
  let r' := Syn.shift r
  let c' := Syn.shift c
  let i' := Syn.shift i
  let p' := profile S' r' c'
  let d' := columnCount p'
  let F' := familyAt S' (succ r') c'
  let Δ := lt (var 0) (columnCount (Syn.shift p)) :: Γ.map Fm.shift
  have hc' : Δ ⊢[PRAAx] lt c' (tableSize S') := by
    have h : Δ ⊢[PRAAx] (lt c (tableSize S)).shift := hc.shift.wk
    simpa only [c', S', Fm.shift, Syn.shift, subst_lt, subst_tableSize] using h
  have hi' : Δ ⊢[PRAAx] lt i' (length F') := by
    have h : Δ ⊢[PRAAx] (lt i (length F)).shift := hi.shift.wk
    simpa only [i', F', S', r', c', F, Fm.shift, Syn.shift, subst_lt, subst_length, subst_familyAt, subst_succ] using h
  have hj' : Δ ⊢[PRAAx] lt (var 0) d' := by
    have h : Δ ⊢[PRAAx] lt (var 0) (columnCount (Syn.shift p)) := Prf.hyp0
    simpa only [p, d', p', S', r', c', Syn.shift, subst_profile] using h
  have valid' : Δ ⊢[PRAAx] fillingValid D' d' := by
    have h : Δ ⊢[PRAAx] (fillingValid D d).shift := valid.shift.wk
    simpa only [D', p, d, d', p', S', r', c', Fm.shift, Syn.shift, subst_fillingValid, subst_columnCount,
      subst_profile] using h
  have shape' : Δ ⊢[PRAAx] tableDiagramShape D' U' p' := by
    have h : Δ ⊢[PRAAx] (tableDiagramShape D U p).shift := shape.shift.wk
    simpa only [D', U', p, p', S', r', c', Fm.shift, Syn.shift, subst_tableDiagramShape, subst_profile] using h
  have coverage' : Δ ⊢[PRAAx] rawFibreCoverage D' U' F' d' := by
    have h : Δ ⊢[PRAAx] (rawFibreCoverage D U F d).shift := coverage.shift.wk
    simpa only [D', U', p, d, d', p', F', F, S', r', c', Fm.shift, Syn.shift, subst_rawFibreCoverage, subst_profile,
      subst_columnCount, subst_familyAt, subst_succ] using h
  have out := raw_branch_factor_layout D' U' S' r' c' i' (var 0) hc' hi' hj' valid' shape' coverage'
  simpa only [Δ, D', U', S', r', c', i', p, d, F, P, Syn.shift, subst_entry, subst_diagramPolynomials,
    subst_markedSourceRows, subst_columnCount, subst_length, subst_profile, subst_familyAt, subst_rawFibreMarking,
    subst_rawBranchWord, subst_succ] using out

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchLayout
