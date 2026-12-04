import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingReading

/-!
# Exact counts of shortened columns

At height `i + 1` the deterministic choice removes exactly the
`i`th exponent many boxes whenever the interlacing guard holds.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingWeights

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (activeColour columnCount removed shorterHeights)
open TerminalBorderingReading
  (colourValue heightValue exactHeightCount tallerCount wordDigit removalValue
    read_removed read_shorter_height read_source_interlacing weight_difference)
open TerminalInterlacingWords (interlacingFormula wordBound)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 240000

variable {k : ℕ}

private theorem selected_prefix_count (P : ℕ → Prop) [DecidablePred P] (N q : ℕ) :
    (∑ j ∈ Finset.range N, if P j ∧ (∑ x ∈ Finset.range j, if P x then 1 else 0) < q then 1 else 0) =
      min (∑ j ∈ Finset.range N, if P j then 1 else 0) q := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      by_cases h : P N
      · simp only [h, true_and, if_true]
        split <;> omega
      · simp [h]

/-- Read the literal removal bits in the columns that initially have height `i + 1`. -/
def removedCountAt (p w : PTm k) (e : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (termValue (columnCount p) e),
    if heightValue p e j = i + 1 then termValue (removed p w (num j)) e else 0

theorem read_removed_count (p w : PTm k) (e : Fin k → ℕ) (i : ℕ) :
    removedCountAt p w e i =
      min (exactHeightCount p e (i + 1) (termValue (columnCount p) e)) (wordDigit p w e i) := by
  let P (j : ℕ) := colourValue p e j = termValue (activeColour p) e ∧ heightValue p e j = i + 1
  change _ = min (∑ j ∈ Finset.range (termValue (columnCount p) e), if P j then 1 else 0) _
  rw [← selected_prefix_count P _ _]
  unfold removedCountAt
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : heightValue p e j = i + 1
  · simp [P, h, read_removed, removalValue, exactHeightCount]
  · simp [P, h]

/-- Every accepted exponent word removes the exact number of boxes in each height group. -/
theorem removes_source_exponents (p w : PTm k) (e : Fin k → ℕ)
    (bound : termValue w e < termValue (wordBound p) e)
    (admissible : naturalTerms.Holds (interlacingFormula p w) e) (i : ℕ) :
    removedCountAt p w e i = wordDigit p w e i := by
  have guard := (read_source_interlacing p w e bound).1 admissible i
  rw [weight_difference] at guard
  rw [read_removed_count, Nat.min_eq_right guard]

/-- The original column weight of colour `q` at position `i`. -/
def colourWeightAt (p : PTm k) (e : Fin k → ℕ) (q i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (termValue (columnCount p) e),
    if colourValue p e j = q ∧ i < heightValue p e j then 1 else 0

/-- The same weight read from the actual shortened height sequence. -/
def shorterColourWeightAt (p w : PTm k) (e : Fin k → ℕ) (q i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (termValue (columnCount p) e),
    if colourValue p e j = q ∧ i < termValue (entry (shorterHeights p w) (num j)) e then 1 else 0

private theorem column_weight_removal (p w : PTm k) (e : Fin k → ℕ) (q i j : ℕ) :
    (if colourValue p e j = q ∧ i < heightValue p e j then 1 else 0) =
      (if q = termValue (activeColour p) e ∧ heightValue p e j = i + 1
        then removalValue p w e j else 0) +
      (if colourValue p e j = q ∧ i < heightValue p e j - removalValue p w e j then 1 else 0) := by
  by_cases selected : 0 < heightValue p e j ∧ colourValue p e j = termValue (activeColour p) e ∧
      exactHeightCount p e (heightValue p e j) j < wordDigit p w e (heightValue p e j - 1)
  · simp only [removalValue, selected]
    by_cases h : q = termValue (activeColour p) e
    · simp only [h, true_and, if_true]
      split <;> split <;> split <;> omega
    · simp [h, Ne.symm h]
  · simp [removalValue, selected]

/-- The actual shortened profile satisfies the source bordering weight
identity, with the exponent subtracted only in the active colour. -/
theorem shorter_weight_balance (p w : PTm k) (e : Fin k → ℕ)
    (bound : termValue w e < termValue (wordBound p) e)
    (admissible : naturalTerms.Holds (interlacingFormula p w) e) (q i : ℕ) :
    colourWeightAt p e q i =
      (if q = termValue (activeColour p) e then wordDigit p w e i else 0) +
        shorterColourWeightAt p w e q i := by
  unfold colourWeightAt shorterColourWeightAt
  calc
    _ = ∑ j ∈ Finset.range (termValue (columnCount p) e),
        ((if q = termValue (activeColour p) e ∧ heightValue p e j = i + 1
          then termValue (removed p w (num j)) e else 0) +
        (if colourValue p e j = q ∧ i < termValue (entry (shorterHeights p w) (num j)) e
          then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have read := read_shorter_height p w e ⟨j, Finset.mem_range.mp hj⟩
      rw [read, read_removed]
      exact column_weight_removal p w e q i j
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases hq : q = termValue (activeColour p) e
      · simpa only [hq, true_and, if_true, removedCountAt] using
          removes_source_exponents p w e bound admissible i
      · simp [hq]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingWeights
