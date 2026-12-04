import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingReading

/-!
# Every source exponent occurs in the literal word enumeration

The height bound accounts for all nonzero positions of a source
exponent. The radix exceeds the number of columns, so the finite
choices fit exactly in one bounded word with its original digits.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingReading

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms naturalTerms_sound termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_succ eval_pw holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry digits_of_list)
open TerminalBorderingColumns (columnCount heightBound exponentRadix)
open TerminalBorderingReading
  (heightValue exactHeightCount tallerCount weight_difference wordDigit digit_beyond_height read_source_interlacing)
open TerminalInterlacingWords
  (wordBound interlacingFormula interlacingWords interlacingCount interlacingPosition listed_interlacing)

open scoped BigOperators Fm

set_option autoImplicit false
set_option maxHeartbeats 270000

variable {k : ℕ}

private theorem height_count_le_count (p : PTm k) (e : Fin k → ℕ) (h N : ℕ) :
    exactHeightCount p e h N ≤ N := by
  unfold exactHeightCount
  calc
    _ ≤ ∑ _j ∈ Finset.range N, 1 := Finset.sum_le_sum (fun j _ => by split <;> omega)
    _ = N := by simp

/-- The actual list contains a word with the prescribed source exponent at every slot. -/
theorem source_exponent_listed (p : PTm k) (e : Fin k → ℕ) (γ : ℕ → ℕ)
    (profile_bound : ∀ j < termValue (columnCount p) e,
      heightValue p e j ≤ termValue (heightBound p) e)
    (interlaces : ∀ i, γ i ≤ tallerCount p e i - tallerCount p e (i + 1)) :
    ∃ r : Fin (termValue (interlacingCount p) e), ∀ i,
      wordDigit p (entry (interlacingWords p) (num r.val)) e i = γ i := by
  let L := termValue (heightBound p) e
  let B := termValue (exponentRadix p) e
  have radix : 1 < B := by simp [B, exponentRadix, eval_succ]
  have digit_lt (i : ℕ) : γ i < B := by
    have h := interlaces i
    rw [weight_difference] at h
    exact Nat.lt_of_le_of_lt (h.trans (height_count_le_count p e _ _)) (by simp [B, exponentRadix, eval_succ])
  let xs := List.ofFn (fun i : Fin L => γ i.val)
  let W : PTm k := num (Nat.ofDigits B xs)
  have digits_bounded (x : ℕ) (hx : x ∈ xs) : x < B := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact digit_lt i.val
  have bound : termValue W e < termValue (wordBound p) e := by
    dsimp only [W]
    rw [eval_numeral, wordBound, eval_pw]
    simpa only [xs, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length radix digits_bounded
  have digit_matches (i : ℕ) : wordDigit p W e i = γ i := by
    by_cases hi : i < L
    · have h := digits_of_list B radix xs i (by simpa only [xs, List.length_ofFn] using hi) digits_bounded
      simpa only [wordDigit, W, B, xs, eval_numeral, List.getElem_ofFn] using h
    · have hterm : exactHeightCount p e (i + 1) (termValue (columnCount p) e) = 0 := by
        unfold exactHeightCount
        apply Finset.sum_eq_zero
        intro j hj
        apply if_neg
        intro h
        have top := profile_bound j (Finset.mem_range.mp hj)
        have outside : termValue (heightBound p) e ≤ i := Nat.le_of_not_gt hi
        omega
      have h := interlaces i
      rw [weight_difference, hterm] at h
      have zero : γ i = 0 := by omega
      rw [digit_beyond_height p W e bound i (Nat.le_of_not_gt hi), zero]
  have good : naturalTerms.Holds (interlacingFormula p W) e :=
    (read_source_interlacing p W e bound).2 (fun i => by rw [digit_matches]; exact interlaces i)
  have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt W (wordBound p) ⟶ interlacingFormula p W ⟶
      lt (interlacingPosition p W) (interlacingCount p) ⋏
        entry (interlacingWords p) (interlacingPosition p W) ≐ W :=
    .impI (.impI (listed_interlacing p W Prf.hyp1 Prf.hyp0))
  have found := naturalTerms_sound proof e (by simp) ((holds_lt _ _ e).2 bound) good
  let r : Fin (termValue (interlacingCount p) e) := ⟨termValue (interlacingPosition p W) e,
    (holds_lt _ _ e).1 found.1⟩
  refine ⟨r, ?_⟩
  intro i
  have code : termValue (entry (interlacingWords p) (num r.val)) e = termValue W e := by
    rw [eval_entry, eval_numeral]
    change RuntimeDeterminantPermutationReading.entryValue (termValue (interlacingWords p) e)
      (termValue (interlacingPosition p W) e) = _
    rw [← eval_entry]
    exact found.2
  simpa only [wordDigit, code] using digit_matches i

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingReading
