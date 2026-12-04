import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTableProducts

/-!
# Row order in the compiled source family

The recursive construction keeps the earlier global ordinals in place
and appends the new global ordinal last in each affected column. Each
column is therefore strictly increasing before taking any determinants.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowsOrdered

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalBorderingColumns (columnCount shorterHeight shorterHeights removed)
open TerminalBorderingFillings (borderFilling)
open TerminalBorderingFillingReading (read_border_prefix read_border_last read_restoreLocal)
open TerminalBorderingReading (heightValue)
open TerminalSourceFamilyShapeReading (ProfileValid packedShape packedHeight)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceFamilyTableProducts (compiled_family_is_source)
open TerminalSourceFamilyStageReading (WordMember)
open TerminalRecursiveSourceFamily (SourceShape assignment value heightAtCode rowAt
  sourceProfile branchWord restoredRows recursiveFamily source_column_count source_height restored_row_at
  shorter_height_code height_decomposition removed_at_most_one recursive_family_valid)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

/-- Every existing source column uses strictly increasing global rows.
At the successor step, the old rows remain fixed and every one of
them is smaller than the appended row. -/
theorem recursive_family_rows_ordered (S : SourceShape) (r : ℕ) (H P : PTm 0)
    (member : P ∈ recursiveFamily S r H) :
    ∀ (j : Fin S.columns), StrictMono (fun a : Fin (heightAtCode H j.val) => rowAt P j.val a.val) := by
  induction r generalizing H P with
  | zero =>
    intro j a b ab
    have bound := (recursive_family_valid S 0 H P member) j b.val b.isLt
    omega
  | succ r ih =>
    let p := sourceProfile S r H
    rw [recursiveFamily] at member
    obtain ⟨z, _, branch⟩ := List.mem_flatMap.mp member
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp branch
    let w := branchWord p z
    let X := restoredRows S r
    intro j a b ab
    have width : j.val < value (columnCount p) := by rw [source_column_count]; exact j.isLt
    let short := value (shorterHeight p w (num j.val))
    let cut := value (removed p w (num j.val))
    have shape : short + cut = heightAtCode H j.val :=
      (height_decomposition p w j.val).trans (source_height S r H j.val)
    have readHeight : heightAtCode (shorterHeights p w) j.val = short := shorter_height_code p w width
    have childBound (s : ℕ) (hs : s < short) : rowAt Q j.val s < r :=
      ((recursive_family_valid S r (shorterHeights p w) Q hQ) j s (hs.trans_le readHeight.ge)).1
    have readRow (s : ℕ) (hs : s < short) : rowAt (borderFilling p w X Q) j.val s = rowAt Q j.val s := by
      have noShift := Nat.not_le_of_gt (childBound s hs)
      change ¬ r ≤ termValue (entry (entry Q (num j.val)) (num s)) assignment at noShift
      change termValue (entry (entry (borderFilling p w X Q) (num j.val)) (num s)) assignment =
        termValue (entry (entry Q (num j.val)) (num s)) assignment
      have last : termValue (entry X (num j.val)) assignment = r := restored_row_at S r j
      rw [read_border_prefix p w X Q assignment width hs, read_restoreLocal, last]
      simp only [if_neg noShift, Nat.add_zero]
    have aLtB : a.val < b.val := ab
    have bLive := b.isLt
    have one := removed_at_most_one p w j.val
    have aOld : a.val < short := by omega
    change rowAt (borderFilling p w X Q) j.val a.val < rowAt (borderFilling p w X Q) j.val b.val
    rw [readRow _ aOld]
    by_cases bOld : b.val < short
    · rw [readRow _ bOld]
      exact ih (shorterHeights p w) Q hQ j (a := ⟨a.val, aOld.trans_le readHeight.ge⟩)
        (b := ⟨b.val, bOld.trans_le readHeight.ge⟩) aLtB
    · have lastOrdinal : b.val = short := by omega
      have hasLast : short < heightValue p assignment j.val := by
        rw [source_height]
        omega
      have last : rowAt (borderFilling p w X Q) j.val b.val = r := by
        rw [lastOrdinal]
        exact (read_border_last p w X Q assignment width hasLast).trans (restored_row_at S r j)
      exact last.symm ▸ childBound _ aOld

/-- The actual compiled numerical words inherit the same strict row
order through the exact recursive-list readback. -/
theorem compiled_family_rows_ordered (S : SourceShape) (r : ℕ) (H : PTm 0) (v : ℕ)
    (valid : ProfileValid S H)
    (member : WordMember assignment (familyAt (packedShape S) (num r) (packedHeight S H)) v)
    (j : Fin S.columns) :
    StrictMono (fun a : Fin (heightAtCode H j.val) => rowAt (num v) j.val a.val) := by
  obtain ⟨P, mem, eq⟩ := (compiled_family_is_source S r H v valid).1 member
  have same (a : Fin (heightAtCode H j.val)) : rowAt (num v) j.val a.val = rowAt P j.val a.val := by
    simp only [rowAt, value, eval_entry, eval_numeral, eq]
  intro a b ab
  change rowAt (num v) j.val a.val < rowAt (num v) j.val b.val
  rw [same a, same b]
  exact recursive_family_rows_ordered S r H P mem j ab

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowsOrdered
