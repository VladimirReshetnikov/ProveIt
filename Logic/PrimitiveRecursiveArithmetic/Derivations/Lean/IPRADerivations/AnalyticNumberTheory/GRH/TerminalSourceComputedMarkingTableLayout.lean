import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingBranch
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceFamilyRemovedRow

/-!
# Read the selected source marking through its actual table member

Choose a live output index for the selected marking's numerical word.
The branch is decoded by the PR inverse lookup used in the uniform
removed-row theorem. The source fibre maps read the same live rows,
so the object's membership certificate also holds for the marking.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingTableLayout

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_height_at)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily)
open TerminalSourceDiagramComputedBasis (computedCodes computedIndices computedPrefixMarking)
open TerminalSourceComputedMarkingBranch (computedMarkedGlobalRows computed_marking_global_row)
open TerminalSourceComputedMarkingLayout (computedMarkingProfile computed_marking_height computed_marking_column_count
  computed_marking_row_layout)
open TerminalSourceFamilyShapeReading (packedShape packedHeight packed_height_bound)
open TerminalSourceFamilyTable (tableSize columns profile familyAt familyTable restoreRows childTable)
open TerminalSourceFamilyBranchLookup (memberBranch)
open TerminalSourceFamilyRemovedRow (family_at_succ_removed_row)
open TerminalBorderingColumns (columnCount heightAt removed shorterHeight shorter_height_balance input_column_count)
open TerminalInterlacingWords (interlacingWords)
open TerminalRecursiveSourceFamily (value rowAt heightAtCode)
open TerminalFillingMarkingValidity (holds_bounded_all)
open TerminalFillingSourceRowProjection (sourceRowLayout)
open TerminalFillingRowProjection (rowAbsent subst_rowAbsent)
open TerminalFillingDiagramRows (diagramPolynomials)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n k : ℕ} {Γ : List (Fm PTm k)}
variable {Row Colour : Type} {m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

private theorem removed_row_of_equal_entries (R Q p w j u : PTm k)
    (same : Γ ⊢[PRAAx] entriesEqual R Q (heightAt p j))
    (raw : Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent Q (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry Q (shorterHeight p w j) ≐ u))) :
    Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent R (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry R (shorterHeight p w j) ≐ u)) := by
  let H := heightAt p j
  let K := shorterHeight p w j
  refine .andI (.impI ?_) (.impI ?_)
  · have abs : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] rowAbsent Q H u := .impE raw.andE₁.wk Prf.hyp0
    unfold rowAbsent
    refine .allI (.impI ?_)
    let a : PTm (k+1) := var 0
    let Δ := lt a (Syn.shift H) :: ((removed p w j ≐ zero) :: Γ).map Fm.shift
    have eqs : Δ ⊢[PRAAx] entriesEqual (Syn.shift R) (Syn.shift Q) (Syn.shift H) := by
      have shifted : Δ ⊢[PRAAx] (entriesEqual R Q H).shift := same.wk.shift.wk
      simpa only [Fm.shift, Syn.shift, subst_entriesEqual] using shifted
    have abs' : Δ ⊢[PRAAx] rowAbsent (Syn.shift Q) (Syn.shift H) (Syn.shift u) := by
      have shifted : Δ ⊢[PRAAx] (rowAbsent Q H u).shift := abs.shift.wk
      simpa only [Fm.shift, Syn.shift, subst_rowAbsent] using shifted
    have gate : Δ ⊢[PRAAx] lt a (Syn.shift H) ⟶ neg (entry (Syn.shift Q) a ≐ Syn.shift u) := by
      unfold rowAbsent at abs'
      ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_entry] using abs'.allE a
    have absent := Prf.impE gate Prf.hyp0
    have eq := entries_at (Syn.shift R) (Syn.shift Q) (Syn.shift H) a eqs Prf.hyp0
    exact .impI (.impE absent.wk (eq.wk.eqSymm.eqTrans Prf.hyp0))
  · have atLast : (removed p w j ≐ one) :: Γ ⊢[PRAAx] lt K H := by
      have height : (removed p w j ≐ one) :: Γ ⊢[PRAAx] H ≐ succ K :=
        (shorter_height_balance p w j).wk.eqSymm.eqTrans ((congrAdd (.eqRefl K) Prf.hyp0).eqTrans
          ((add_succ K zero).eqTrans (congrSucc (add_zero K))))
      exact lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
    exact (entries_at R Q H K same.wk atLast).eqTrans (.impE raw.andE₂.wk Prf.hyp0)

private theorem empty_subst : (fun i => num (Assignment i) : Fin 0 → PTm 0) = var := by
  funext i
  exact i.elim0

private theorem entries_equal_of_readback (R Q H : PTm 0)
    (agree : ∀ a : Fin (value H), value (entry R (num a.val)) = value (entry Q (num a.val))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] entriesEqual R Q H := by
  let form : BFm 0 := .all H (.eq (entry (Syn.shift R) (var 0)) (entry (Syn.shift Q) (var 0)))
  have hold : naturalTerms.Holds (formula form) Assignment := by
    change naturalTerms.Holds (entriesEqual R Q H) Assignment
    unfold entriesEqual
    apply holds_bounded_all
    intro a
    simp only [Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact agree a
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] formula form
  simpa only [empty_subst, Fm.subst_id] using prove_bounded_at_numerals form Assignment hold

private theorem row_at_value_congr (P Q : PTm 0) (j a : ℕ) (same : value P = value Q) :
    rowAt P j a = rowAt Q j a := by
  change termValue P TerminalRecursiveSourceFamily.assignment =
    termValue Q TerminalRecursiveSourceFamily.assignment at same
  simp only [rowAt, value, eval_entry, eval_numeral, same]

/-- The actual marked global row word reads the same entries as an
actual computed table word with the selected marking's numerical code. -/
theorem marking_entries_agree_with_table
    {A : PrefixDiagram Row Colour (n+1) m colour colourAt}
    (B : CertifiedProfile A) (i : Fin (computedCodes B).card) (t : ℕ)
    (code : value (entry (computedFamily B) (num t)) = (computedIndices B i).val) (j : Fin m) :
    let x := num j.val
    let R := entry (computedMarkedGlobalRows B i) x
    let Q := entry (entry (computedFamily B) (num t)) x
    ([] : List (Fm PTm 0)) ⊢[PRAAx] entriesEqual R Q (heightAt (computedMarkingProfile B n) x) := by
  intro x R Q
  let P := entry (computedFamily B) (num t)
  let H := heightAt (computedMarkingProfile B n) x
  let j' := j.cast B.columns_eq.symm
  have h : value H = heightAtCode B.heights j.val := by
    have height := (computed_marking_height B n j).eqSymm.eqTrans (coded_height_at A j)
    exact ((StandardArithmetic.eval_eq Assignment height).trans (eval_numeral _ _)).trans (B.height_eq j').symm
  refine entries_equal_of_readback R Q H ?_
  intro a
  change rowAt (computedMarkedGlobalRows B i) j.val a.val = rowAt P j.val a.val
  let a' := a.cast h
  have reads := computed_marking_global_row B i j' a'
  have sameCol : j'.val = j.val := Fin.val_cast _ _
  have sameRow : a'.val = a.val := Fin.val_cast _ _
  have marked := congrArg₂ (rowAt (computedMarkedGlobalRows B i)) sameCol sameRow
  have table := congrArg₂ (rowAt (num (computedIndices B i).val)) sameCol sameRow
  exact marked.symm.trans (reads.trans (table.trans
    (row_at_value_congr _ P j.val a.val ((eval_numeral _ _).trans code.symm))))

/-- Read the structural certificate of a selected marking at the
branch returned by primitive-recursive inverse lookup. The selected
live table index and global row agreement are reflected at numerals. -/
theorem computed_marking_layout_at_table_branch
    {A : PrefixDiagram Row Colour (n+1) m colour colourAt} (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) :
    ∃ t : ℕ,
      let S := packedShape B.shape
      let p := computedMarkingProfile B n
      let w := entry (interlacingWords p) (memberBranch p (restoreRows S (num n))
        (childTable (familyTable S (num n)) p) (num t))
      (([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num t) (length (computedFamily B))) ∧
      (([] : List (Fm PTm 0)) ⊢[PRAAx] sourceRowLayout
        (entry (diagramPolynomials (sourceDiagramCode A) (computedPrefixMarking B) (num m)
          (num (computedCodes B).card)) (num i.val))
        (computedMarkedGlobalRows B i) p w (num n)) := by
  obtain ⟨t, bound, code⟩ := (computedIndices B i).property
  refine ⟨t, ?_⟩
  let S := packedShape B.shape
  let c := packedHeight B.shape B.heights
  let p := computedMarkingProfile B n
  let w := entry (interlacingWords p) (memberBranch p (restoreRows S (num n))
    (childTable (familyTable S (num n)) p) (num t))
  have hc := packed_height_bound B.shape B.heights B.valid.1
  have ht : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num t) (length (computedFamily B)) := by
    let F := BFm.lt (num t) (length (computedFamily B))
    have live : naturalTerms.Holds (formula F) Assignment :=
      (holds_lt _ _ Assignment).2 (by simpa only [eval_numeral] using bound)
    change ([] : List (Fm PTm 0)) ⊢[PRAAx] formula F
    simpa only [empty_subst, Fm.subst_id] using prove_bounded_at_numerals F Assignment live
  have readWidth : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount p ≐ columns S := input_column_count _ _ _ _ _
  refine ⟨ht, computed_marking_row_layout B n w (num n) i ?_⟩
  intro j
  have hj : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num j.val) (columns S) :=
    lt_congr (.eqRefl _) ((computed_marking_column_count B n).eqSymm.eqTrans readWidth) (num_lt j.isLt)
  have raw := family_at_succ_removed_row S (num n) c (num t) (num j.val) hc ht hj
  exact removed_row_of_equal_entries _ _ p w (num j.val) (num n)
    (marking_entries_agree_with_table B i t code j) raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingTableLayout
