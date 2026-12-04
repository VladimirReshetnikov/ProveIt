import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceComputedMarkingLayout

/-!
# The final removed row of a computed source marking

Compare the global rows selected by an actual marking to the source
word produced by the recursive table, and recover its final branch.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingBranch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_height_at)
open TerminalSourceDiagramLayout (CodeColumns sourceColumn)
open TerminalSourceDiagramProducts (prefixFillingEquiv prefixFillingEquiv_apply)
open TerminalSourceDiagramBasis (codedPrefixFamily)
open TerminalSourceDiagramComputedRows (CertifiedProfile read_decoded_computed_row)
open TerminalSourceDiagramComputedBasis (computedCodes computedIndices computedPrefixBasis computedPrefixMarking
  computed_prefix_marking_fibre_at)
open TerminalSourceDiagramPairedRows (sourceFibreRows source_fibre_row_at)
open TerminalSourceComputedMarkingLayout (computedMarkingProfile computed_marking_row_layout)
open TerminalFillingMarkedPairedRows (markedSourceRows marked_source_rows_at selected_source_row_at)
open TerminalFillingProductAction (height)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingSourceRowProjection (sourceRowLayout)
open TerminalFillingRowProjection (rowAbsent)
open TerminalFillingMarkingValidity (holds_bounded_all)
open TerminalSourceFamilyShapeReading (table_source_profile)
open TerminalSourceFamilyTableProducts (compiled_family_is_source)
open TerminalRecursiveSourceFamily (value rowAt heightAtCode sourceProfile
  Branch branchWord shorter_height_code height_decomposition source_height source_column_count
  restoredRows restored_row_at recursiveFamily recursive_family_valid)
open TerminalBorderingColumns (columnCount heightAt shorterHeight shorterHeights removed)
open TerminalBorderingFillings (borderFilling)
open TerminalBorderingFillingReading (read_border_prefix read_border_last read_restoreLocal)
open TerminalBorderingReading (heightValue)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

noncomputable section

/-- The compiled word's global rows, read through the actual source marking. -/
def computedMarkedGlobalRows (B : CertifiedProfile A) (i : Fin (computedCodes B).card) : PTm 0 :=
  markedSourceRows (sourceDiagramCode A) (computedPrefixMarking B) (sourceFibreRows A) (num m) (num i.val)

/-- A live slot in the actual marked global row word agrees with the
corresponding slot of the word emitted by the computed table. -/
theorem computed_marking_global_row (B : CertifiedProfile A) (i : Fin (computedCodes B).card)
    (j : Fin B.shape.columns) (r : Fin (heightAtCode B.heights j.val)) :
    rowAt (computedMarkedGlobalRows B i) j.val r.val = rowAt (num (computedIndices B i).val) j.val r.val := by
  let j₀ := j.cast B.columns_eq
  let i' : Fin (termValue (num (computedCodes B).card) Assignment) := i.cast (eval_numeral _ _).symm
  let j' : CodeColumns m := j₀.cast (eval_numeral _ _).symm
  let h := height (entry (sourceDiagramCode A) (num j.val))
  let S := entry (entry (computedPrefixMarking B) (num i.val)) (num j.val)
  let U := entry (sourceFibreRows A) (num j.val)
  have heightEq : termValue h Assignment = heightAtCode B.heights j.val :=
    ((StandardArithmetic.eval_eq Assignment (coded_height_at A j₀)).trans (eval_numeral _ _)).trans
      (B.height_eq j).symm
  let r' : Fin (termValue h Assignment) := r.cast heightEq.symm
  have hj : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num j.val) (num m) := num_lt j₀.isLt
  have hr : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num r.val) h :=
    lt_congr (.eqRefl _) (coded_height_at A j₀).eqSymm (num_lt (r.cast (B.height_eq j)).isLt)
  have col := marked_source_rows_at (Γ := []) (sourceDiagramCode A) (computedPrefixMarking B)
    (sourceFibreRows A) (num m) (num i.val) (num j.val) hj
  have slot := (entry_congr col (.eqRefl (num r.val))).eqTrans (selected_source_row_at U S h (num r.val) hr)
  let F := codedPrefixFamily A (computedPrefixBasis B) i' j' r'
  let selectorIndex := (A.fibre (sourceColumn j')).symm F
  have selector : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry S (num r.val) ≐ num selectorIndex.val :=
    computed_prefix_marking_fibre_at B i' j' r'
  have fibre := source_fibre_row_at A (sourceColumn j') selectorIndex
  have read : rowAt (computedMarkedGlobalRows B i) j.val r.val =
      (A.enumeration (A.fibre (sourceColumn j') selectorIndex).val).val :=
    (StandardArithmetic.eval_eq Assignment (slot.eqTrans ((entry_congr (.eqRefl U) selector).eqTrans fibre))).trans
      (eval_numeral _ _)
  rw [read, read_decoded_computed_row B (computedIndices B i) j r]
  have F_eq := prefixFillingEquiv_apply A (computedPrefixBasis B (i'.cast (eval_numeral _ _))) j' r'
  change F = _ at F_eq
  rw [show A.fibre (sourceColumn j') selectorIndex = F from (A.fibre (sourceColumn j')).apply_symm_apply F, F_eq]
  rfl

/-- The final branch of the actual compiled word has a shorter word in
the original recursive family. -/
theorem computed_marking_final_branch
    {A : PrefixDiagram Row Colour (n + 1) m colour colourAt} (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) :
    let p := sourceProfile B.shape n B.heights
    ∃ (b : Branch p) (Q : PTm 0), Q ∈ recursiveFamily B.shape n (shorterHeights p (branchWord p b)) ∧
      value (borderFilling p (branchWord p b) (restoredRows B.shape n) Q) = (computedIndices B i).val := by
  obtain ⟨P, member, equal⟩ := (compiled_family_is_source B.shape (n + 1) B.heights (computedIndices B i).val B.valid).1
    (computedIndices B i).property
  rw [recursiveFamily] at member
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp member
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hb
  exact ⟨b, Q, hQ, equal⟩

private def membershipSyntax (R p w x u : PTm 0) : BFm 0 :=
  .and (.imp (.eq (removed p w x) zero)
    (.all (heightAt p x) (.not (.eq (entry (Syn.shift R) (var 0)) (Syn.shift u)))))
    (.imp (.eq (removed p w x) one) (.eq (entry R (shorterHeight p w x)) u))

private theorem final_branch_membership
    {A : PrefixDiagram Row Colour (n + 1) m colour colourAt} (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) (b : Branch (sourceProfile B.shape n B.heights))
    (Q : PTm 0)
    (member : Q ∈ recursiveFamily B.shape n (shorterHeights (sourceProfile B.shape n B.heights)
      (branchWord (sourceProfile B.shape n B.heights) b)))
    (eq : value (borderFilling (sourceProfile B.shape n B.heights)
      (branchWord (sourceProfile B.shape n B.heights) b) (restoredRows B.shape n) Q) = (computedIndices B i).val)
    (j : Fin m) :
    let w := branchWord (sourceProfile B.shape n B.heights) b
    let p := computedMarkingProfile B n
    let x := num j.val
    let R := entry (computedMarkedGlobalRows B i) x
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (((removed p w x ≐ zero) ⟶ rowAbsent R (heightAt p x) (num n)) ⋏
        ((removed p w x ≐ one) ⟶ entry R (shorterHeight p w x) ≐ num n)) := by
  let p₀ := sourceProfile B.shape n B.heights
  let p := computedMarkingProfile B n
  let w := branchWord p₀ b
  let j' := j.cast B.columns_eq.symm
  let x : PTm 0 := num j.val
  let R := entry (computedMarkedGlobalRows B i) x
  let S := membershipSyntax R p w x (num n)
  let Q' := borderFilling p₀ w (restoredRows B.shape n) Q
  let short := value (shorterHeight p₀ w x)
  let box := value (removed p₀ w x)
  have pj : j.val < value (columnCount p₀) := by
    rw [source_column_count]
    exact j'.isLt
  have sourceHeight : value (heightAt p₀ x) = heightAtCode B.heights j.val :=
    source_height B.shape n B.heights j.val
  have shape : short + box = heightAtCode B.heights j.val :=
    (height_decomposition p₀ w j.val).trans sourceHeight
  have profileEq : ([] : List (Fm PTm 0)) ⊢[PRAAx] p ≐ p₀ := table_source_profile B.shape n B.heights B.valid
  have readHeight : value (heightAt p x) = heightAtCode B.heights j.val := by
    have h : ([] : List (Fm PTm 0)) ⊢[PRAAx] heightAt p x ≐ heightAt p₀ x := by
      ipra_congr (heightAt (var 0) (var 1) : PTm 2) with [profileEq, .eqRefl x]
    exact (StandardArithmetic.eval_eq Assignment h).trans sourceHeight
  have readRemoved : value (removed p w x) = box := by
    have h : ([] : List (Fm PTm 0)) ⊢[PRAAx] removed p w x ≐ removed p₀ w x := by
      ipra_congr (removed (var 0) (var 1) (var 2) : PTm 3) with [profileEq, .eqRefl w, .eqRefl x]
    exact StandardArithmetic.eval_eq Assignment h
  have readShort : value (shorterHeight p w x) = short := by
    have h : ([] : List (Fm PTm 0)) ⊢[PRAAx] shorterHeight p w x ≐ shorterHeight p₀ w x := by
      ipra_congr (shorterHeight (var 0) (var 1) (var 2) : PTm 3) with [profileEq, .eqRefl w, .eqRefl x]
    exact StandardArithmetic.eval_eq Assignment h
  have markedRow (a : ℕ) (live : a < heightAtCode B.heights j.val) :
      value (entry R (num a)) = rowAt Q' j.val a := by
    have read := computed_marking_global_row B i j' ⟨a, live⟩
    have word : termValue Q' TerminalRecursiveSourceFamily.assignment = (computedIndices B i).val := eq
    change rowAt (computedMarkedGlobalRows B i) j.val a = rowAt (num (computedIndices B i).val) j.val a at read
    exact read.trans (by simp only [rowAt, value, eval_entry, eval_numeral, word])
  have restored : termValue (entry (restoredRows B.shape n) (num j.val)) Assignment = n :=
    restored_row_at B.shape n j'
  have oldRow (a : ℕ) (live : a < heightAtCode B.heights j.val) (before : a < short) :
      value (entry R (num a)) < n := by
    have good := (recursive_family_valid B.shape n _ Q member) j' a (by
      change a < heightAtCode (shorterHeights p₀ w) j.val
      rw [shorter_height_code p₀ w pj]
      exact before)
    have oldBound : termValue (entry (entry Q (num j.val)) (num a)) Assignment < n := good.1
    have beforeRestored := Nat.not_le_of_gt oldBound
    rw [markedRow a live]
    change termValue (entry (entry Q' (num j.val)) (num a)) Assignment < n
    rw [show Q' = borderFilling p₀ w (restoredRows B.shape n) Q from rfl,
      read_border_prefix p₀ w (restoredRows B.shape n) Q Assignment pj before, read_restoreLocal, restored]
    simpa only [if_neg beforeRestored, Nat.add_zero] using oldBound
  have holds : naturalTerms.Holds (formula S) Assignment := by
    change naturalTerms.Holds (((removed p w x ≐ zero) ⟶ rowAbsent R (heightAt p x) (num n)) ⋏
      ((removed p w x ≐ one) ⟶ entry R (shorterHeight p w x) ≐ num n)) Assignment
    refine ⟨?_, ?_⟩
    · intro absent
      have bit : box = 0 := readRemoved.symm.trans (absent.trans (eval_numeral 0 Assignment))
      unfold rowAbsent
      apply holds_bounded_all
      intro a
      simp only [subst_neg, Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      change value (entry R (num a.val)) = value (num n) → False
      have live : a.val < heightAtCode B.heights j.val := a.isLt.trans_le readHeight.le
      have before : a.val < short := by omega
      exact fun h => (Nat.ne_of_lt (oldRow a.val live before)) (h.trans (eval_numeral _ _))
    · intro present
      change value (removed p w x) = value one at present
      have bit : box = 1 := readRemoved.symm.trans (present.trans (eval_numeral 1 _))
      have live : short < heightAtCode B.heights j.val := by omega
      have last := (read_border_last p₀ w (restoredRows B.shape n) Q Assignment pj
        (show short < heightValue p₀ Assignment j.val from live.trans_le sourceHeight.ge)).trans restored
      change value (entry R (shorterHeight p w x)) = value (num n)
      have h : value (entry R (shorterHeight p w x)) = value (entry R (num short)) := by
        simp only [value, eval_entry, readShort, eval_numeral]
      exact h.trans ((markedRow short live).trans (last.trans (eval_numeral _ _).symm))
  have emptySubst : (fun a => num (Assignment a) : Fin 0 → PTm 0) = var := by
    funext a
    exact a.elim0
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] formula S
  simpa only [emptySubst, Fm.subst_id] using prove_bounded_at_numerals S Assignment holds

/-- Each actual computed marking has a final interlacing branch
whose removed row satisfies the full closed object layout. -/
theorem computed_marking_final_row_layout
    {A : PrefixDiagram Row Colour (n + 1) m colour colourAt} (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) :
    ∃ b : Branch (sourceProfile B.shape n B.heights),
      ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceRowLayout
        (entry (diagramPolynomials (sourceDiagramCode A) (computedPrefixMarking B) (num m)
          (num (computedCodes B).card)) (num i.val))
        (computedMarkedGlobalRows B i) (computedMarkingProfile B n) (branchWord (sourceProfile B.shape n B.heights) b) (num n) := by
  obtain ⟨b, Q, member, eq⟩ := computed_marking_final_branch B i
  exact ⟨b, computed_marking_row_layout B n _ _ i (final_branch_membership B i b Q member eq)⟩

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingBranch
