import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillingReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# The recursive family of bordered source filling words

Use global row ordinals in the recursive words and remove the last
ordinal at each step. Every surviving ordinal stays fixed. The set of
columns, their colours, and the chosen height horizon are shared by all
branches. The colours of rows are read from a single fixed sequence.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRecursiveSourceFamily

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (empty)
open StandardArithmetic (eval_add eval_zero eval_succ holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalBorderingColumns (inputs columnCount colourAt heightAt activeColour removed shorterHeight
  shorterHeights input_column_count input_colour_at input_height_at input_active_colour
  shorter_height_at shorter_height_balance removed_le_one)
open TerminalBorderingFillings (borderFilling)
open TerminalBorderingFillingReading (read_border_prefix read_border_last read_restoreLocal)
open TerminalBorderingReading (heightValue colourValue read_removed removalValue)
open TerminalInterlacingWords (interlacingWords interlacingCount wordBound interlacingFormula
  retained_word_bound retained_interlacing)
open TerminalSignedTableReading (vectorCode vector_entry)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

/-- Common column shape data and the fixed lists of row and column colours. -/
structure SourceShape where
  columns : ℕ
  horizon : ℕ
  rowColours : PTm 0
  columnColours : PTm 0

abbrev assignment : Fin 0 → ℕ := Fin.elim0

abbrev value (t : PTm 0) : ℕ := termValue t assignment

def heightAtCode (H : PTm 0) (j : ℕ) : ℕ := value (entry H (num j))

def rowColour (S : SourceShape) (a : ℕ) : ℕ := value (entry S.rowColours (num a))

def columnColour (S : SourceShape) (j : ℕ) : ℕ := value (entry S.columnColours (num j))

def rowAt (P : PTm 0) (j i : ℕ) : ℕ := value (entry (entry P (num j)) (num i))

/-- Profile exposed to the interlacing primitive when row `r` is removed. -/
def sourceProfile (S : SourceShape) (r : ℕ) (H : PTm 0) : PTm 0 :=
  inputs S.columnColours H (entry S.rowColours (num r)) (num S.columns) (num S.horizon)

abbrev Branch (p : PTm 0) := Fin (value (interlacingCount p))

def branchWord (p : PTm 0) (b : Branch p) : PTm 0 :=
  entry (interlacingWords p) (num b.val)

/-- Every column uses the global ordinal of the same eliminated row. -/
def restoredRows (S : SourceShape) (r : ℕ) : PTm 0 :=
  vectorCode fun _ : Fin S.columns => num r

/-- The one filling of the shape with all heights zero. -/
def emptyFilling (S : SourceShape) : PTm 0 :=
  vectorCode fun _ : Fin S.columns => empty

noncomputable section

/-- Enumerate the source family in the order of the literal interlacing list
and then in the order of each recursively generated child family. -/
def recursiveFamily (S : SourceShape) : ℕ → PTm 0 → List (PTm 0)
  | 0, H => if ∀ j : Fin S.columns, heightAtCode H j.val = 0 then [emptyFilling S] else []
  | r + 1, H =>
    let p := sourceProfile S r H
    (List.finRange (value (interlacingCount p))).flatMap fun b =>
      let w := branchWord p b
      (recursiveFamily S r (shorterHeights p w)).map (borderFilling p w (restoredRows S r))

theorem source_column_count (S : SourceShape) (r : ℕ) (H : PTm 0) :
    value (columnCount (sourceProfile S r H)) = S.columns :=
  (StandardArithmetic.eval_eq assignment (input_column_count _ _ _ _ _)).trans (eval_numeral _ _)

theorem source_height (S : SourceShape) (r : ℕ) (H : PTm 0) (j : ℕ) :
    heightValue (sourceProfile S r H) assignment j = heightAtCode H j :=
  StandardArithmetic.eval_eq assignment (input_height_at _ _ _ _ _ _)

theorem source_column_colour (S : SourceShape) (r : ℕ) (H : PTm 0) (j : ℕ) :
    colourValue (sourceProfile S r H) assignment j = columnColour S j :=
  StandardArithmetic.eval_eq assignment (input_colour_at _ _ _ _ _ _)

theorem source_active_colour (S : SourceShape) (r : ℕ) (H : PTm 0) :
    value (activeColour (sourceProfile S r H)) = rowColour S r :=
  StandardArithmetic.eval_eq assignment (input_active_colour _ _ _ _ _)

theorem restored_row_at (S : SourceShape) (r : ℕ) (j : Fin S.columns) :
    value (entry (restoredRows S r) (num j.val)) = r :=
  (StandardArithmetic.eval_eq assignment (vector_entry _ j)).trans (eval_numeral _ _)

theorem branch_bound (p : PTm 0) (b : Branch p) :
    value (branchWord p b) < value (wordBound p) := by
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    lt (num b.val) (interlacingCount p) ⟶ lt (branchWord p b) (wordBound p) :=
    .impI (retained_word_bound p (num b.val) Prf.hyp0)
  exact (holds_lt _ _ assignment).1 (naturalTerms_sound proof assignment (by simp)
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using b.isLt)))

theorem branch_admissible (p : PTm 0) (b : Branch p) :
    naturalTerms.Holds (interlacingFormula p (branchWord p b)) assignment := by
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    lt (num b.val) (interlacingCount p) ⟶ interlacingFormula p (branchWord p b) :=
    .impI (retained_interlacing p (num b.val) Prf.hyp0)
  exact naturalTerms_sound proof assignment (by simp)
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using b.isLt))

theorem shorter_height_code (p w : PTm 0) {j : ℕ}
    (hj : j < value (columnCount p)) :
    heightAtCode (shorterHeights p w) j = value (shorterHeight p w (num j)) := by
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num j) (columnCount p) ⟶
      entry (shorterHeights p w) (num j) ≐ shorterHeight p w (num j) :=
    .impI (shorter_height_at p w (num j) Prf.hyp0)
  exact naturalTerms_sound proof assignment (by simp)
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using hj))

theorem height_decomposition (p w : PTm 0) (j : ℕ) :
    value (shorterHeight p w (num j)) + value (removed p w (num j)) =
      heightValue p assignment j := by
  simpa only [eval_add, heightValue] using
    StandardArithmetic.eval_eq assignment (shorter_height_balance p w (num j))

theorem removed_at_most_one (p w : PTm 0) (j : ℕ) :
    value (removed p w (num j)) ≤ 1 := by
  have hb := (holds_le _ _ assignment).1
    (naturalTerms_sound (removed_le_one (Γ := []) p w (num j)) assignment (by simp))
  simpa only [one, eval_succ, eval_zero] using hb

/-- The supplied exponent horizon covers every live column height. -/
def HeightWithin (S : SourceShape) (H : PTm 0) : Prop :=
  ∀ j : Fin S.columns, heightAtCode H j.val ≤ S.horizon

/-- The source recursion preserves its height horizon. -/
theorem shorter_heights_within (S : SourceShape) (r : ℕ) (H w : PTm 0) (hi : HeightWithin S H) :
    HeightWithin S (shorterHeights (sourceProfile S r H) w) := by
  intro j
  let p := sourceProfile S r H
  have bound : j.val < value (columnCount p) := by rw [source_column_count]; exact j.isLt
  have height := height_decomposition p w j.val
  rw [source_height] at height
  have read := shorter_height_code p w bound
  have horizonBound := hi j
  change heightAtCode (shorterHeights p w) j.val ≤ S.horizon
  omega

/-- The row words use only rows of the correct colour below the allowed
global row count. This condition speaks only about live boxes. -/
def SourceFillingValid (S : SourceShape) (n : ℕ) (H P : PTm 0) : Prop :=
  ∀ (j : Fin S.columns) (i : ℕ), i < heightAtCode H j.val →
    rowAt P j.val i < n ∧ rowColour S (rowAt P j.val i) = columnColour S j.val

private theorem border_mem_valid (S : SourceShape) (r : ℕ) (H P : PTm 0)
    (w : PTm 0)
    (valid : SourceFillingValid S r (shorterHeights (sourceProfile S r H) w) P) :
    SourceFillingValid S (r + 1) H (borderFilling (sourceProfile S r H) w (restoredRows S r) P) := by
  let p := sourceProfile S r H
  intro j i hi
  have hj : j.val < value (columnCount p) := by rw [source_column_count]; exact j.isLt
  let short := value (shorterHeight p w (num j.val))
  let box := value (removed p w (num j.val))
  have shape : short + box = heightAtCode H j.val :=
    (height_decomposition p w j.val).trans (source_height S r H j.val)
  have rowVal : termValue (entry (restoredRows S r) (num j.val)) assignment = r :=
    restored_row_at S r j
  by_cases hShort : i < short
  · have old := valid j i (by rw [shorter_height_code p w hj]; exact hShort)
    have hOld : ¬ r ≤ rowAt P j.val i := Nat.not_le_of_gt old.1
    have same :
        rowAt (borderFilling p w (restoredRows S r) P) j.val i = rowAt P j.val i := by
      simp only [rowAt, value] at hOld ⊢
      rw [read_border_prefix p w (restoredRows S r) P assignment hj hShort, read_restoreLocal, rowVal]
      simp [hOld]
    rw [same]
    exact ⟨old.1.trans (Nat.lt_succ_self _), old.2⟩
  · have bit := removed_at_most_one p w j.val
    have gained : short < heightAtCode H j.val := by omega
    have atLast : i = short := by omega
    have oneBit : box = 1 := by omega
    have same :
        rowAt (borderFilling p w (restoredRows S r) P) j.val i = r := by
      rw [atLast]
      exact (read_border_last p w (restoredRows S r) P assignment hj (by
        change short < heightValue p assignment j.val
        rw [source_height]
        exact gained)).trans rowVal
    have active : colourValue p assignment j.val = value (activeColour p) := by
      change termValue (removed p w (num j.val)) assignment = 1 at oneBit
      rw [read_removed, removalValue] at oneBit
      split at oneBit
      next h => exact h.2.1
      next => contradiction
    rw [same]
    refine ⟨Nat.lt_succ_self _, ?_⟩
    exact (source_active_colour S r H).symm.trans (active.symm.trans (source_column_colour S r H j.val))

/-- Every member of the actual recursive list decodes to a source filling. -/
theorem recursive_family_valid (S : SourceShape) (n : ℕ) (H P : PTm 0)
    (member : P ∈ recursiveFamily S n H) : SourceFillingValid S n H P := by
  induction n generalizing H P with
  | zero =>
    by_cases zero : ∀ j : Fin S.columns, heightAtCode H j.val = 0
    · intro j i hi
      rw [zero j] at hi
      omega
    · simp [recursiveFamily, zero] at member
  | succ r ih =>
    rw [recursiveFamily] at member
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp member
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hb
    exact border_mem_valid S r H Q _ (ih _ _ hQ)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRecursiveSourceFamily
