import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthColumnWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSymmetricPowerReading

/-!
# The computed column word realizes the input monomial

Place one ordered factor for each occurrence of an input column.
The actual bounded word search succeeds whenever the supplied input
exponents sum to the original degree.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_pw holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (read_digit)
open HeckeColengthAssignmentHistogram
  (assignmentCount assignmentBit eval_assignment_count eval_assignment_bit_iff)
open HeckeColengthColumnWord (columnWord column_word_of_witness column_word_accepted)
open HeckeColengthSymmetricAssignment (rowHistogram)
open HeckeColengthSymmetricPowerReading (assignmentEquiv assignmentRows)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ}

private theorem exists_orderedColumns {d N : ℕ} (counts : Fin d → ℕ) (h : ∑ r, counts r = N) :
    ∃ columns : Fin N → Fin d, ∀ r, rowHistogram columns r = counts r := by
  let S := Σ r : Fin d, Fin (counts r)
  have size : Fintype.card S = N := by simpa [S, Fintype.card_sigma] using h
  let labels := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (labels i).1, ?_⟩
  intro r
  unfold rowHistogram
  calc
    _ = ∑ s : S, if s.1 = r then 1 else 0 := labels.sum_comp _
    _ = counts r := by
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ c : Fin d, if c = r then counts c else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c = r <;> simp [hc]
        _ = _ := by simp

/-- In the standard model the literal search returns an in-range
column word, and its actual counts are the input exponents. -/
theorem read_column_word_counts (d N A : PTm k) (e : Fin k → ℕ)
    (hd : 1 < termValue d e)
    (hTotal : (∑ r : Fin (termValue d e), termValue (entry A (num r.val)) e) = termValue N e) :
    termValue (columnWord d N A) e < (termValue d e)^(termValue N e) ∧
      ∀ r : Fin (termValue d e),
        termValue (assignmentCount d N (columnWord d N A) (num r.val)) e = termValue (entry A (num r.val)) e := by
  let counts (r : Fin (termValue d e)) := termValue (entry A (num r.val)) e
  obtain ⟨columns, histogram⟩ := exists_orderedColumns counts hTotal
  let enum := assignmentEquiv (N := termValue N e) hd
  let w := enum.symm columns
  let W : PTm k := num w.val
  have oneValue : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  have valid : termValue (assignmentBit d N W A) e = 1 :=
    (eval_assignment_bit_iff d N W A e).2 (by
      intro r
      rw [eval_assignment_count _ _ _ _ e (Nat.zero_lt_of_lt hd), show termValue W e = w.val from eval_numeral _ _,
        eval_numeral]
      calc
        _ = rowHistogram (enum w) r := by
          unfold rowHistogram
          refine Finset.sum_congr rfl fun i _ => ?_
          change (if (enum w i).val = r.val then 1 else 0) = if enum w i = r then 1 else 0
          simp only [Fin.val_inj]
        _ = _ := by rw [show enum w = columns from enum.apply_symm_apply columns]; exact histogram r)
  have bound := (holds_lt W (pw d N) e).2 (by rw [show termValue W e = w.val from eval_numeral _ _, eval_pw]; exact w.isLt)
  have pass : naturalTerms.Holds (assignmentBit d N W A ≐ one) e := valid.trans oneValue.symm
  let result := columnWord d N A
  have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt W (pw d N) ⟶
      (assignmentBit d N W A ≐ one) ⟶ lt result (pw d N) :=
    .impI (.impI (column_word_of_witness _ _ _ _ Prf.hyp1 Prf.hyp0))
  have success := naturalTerms_sound proof e (by simp) bound pass
  have accept : ([] : List (Fm PTm k)) ⊢[PRAAx] lt result (pw d N) ⟶
      assignmentBit d N result A ≐ one := .impI (column_word_accepted _ _ _ Prf.hyp0)
  have hPass : termValue (assignmentBit d N result A) e = termValue one e :=
    naturalTerms_sound accept e (by simp) success
  refine ⟨?_, (eval_assignment_bit_iff d N result A e).1 (hPass.trans oneValue)⟩
  simpa only [eval_pw] using (holds_lt result (pw d N) e).1 success

/-- Decode the actual factor columns selected by the bounded search. -/
def readColumns (d N A : PTm k) (e : Fin k → ℕ) (hd : 0 < termValue d e)
    (i : Fin (termValue N e)) : Fin (termValue d e) :=
  ⟨(termValue (columnWord d N A) e / (termValue d e)^i.val) % termValue d e, Nat.mod_lt _ hd⟩

theorem read_columns_digit (d N A : PTm k) (e : Fin k → ℕ) (hd : 0 < termValue d e)
    (i : Fin (termValue N e)) :
    termValue (digit d (columnWord d N A) (num i.val)) e = (readColumns d N A e hd i).val := by
  rw [read_digit _ _ _ e hd, eval_numeral]
  rfl

/-- The actual factor columns have precisely the requested numbers
of occurrences. -/
theorem read_columns_histogram (d N A : PTm k) (e : Fin k → ℕ) (hd : 1 < termValue d e)
    (hTotal : (∑ r : Fin (termValue d e), termValue (entry A (num r.val)) e) = termValue N e)
    (r : Fin (termValue d e)) :
    rowHistogram (readColumns d N A e (Nat.zero_lt_of_lt hd)) r = termValue (entry A (num r.val)) e := by
  rw [← (read_column_word_counts d N A e hd hTotal).2 r,
    eval_assignment_count _ _ _ _ e (Nat.zero_lt_of_lt hd), eval_numeral]
  unfold rowHistogram
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if readColumns d N A e (Nat.zero_lt_of_lt hd) i = r then 1 else 0) =
    if (readColumns d N A e (Nat.zero_lt_of_lt hd) i).val = r.val then 1 else 0
  simp only [Fin.val_inj]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnReading
