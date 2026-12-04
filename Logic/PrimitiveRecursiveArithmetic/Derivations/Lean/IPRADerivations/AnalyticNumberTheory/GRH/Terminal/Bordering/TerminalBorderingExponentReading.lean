import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingLeadingTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingWeights

/-! # Read the exact leading exponent of the computed bordered columns -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingExponentReading

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open TerminalBorderingColumns (columnCount shorterHeight removed removed_le_one shorter_height_balance)
open TerminalBorderingLeadingTerm (HasLeadingTerm rowExpansion prefixMinor borderedRows
  bordered_prefix_minor_product)
open TerminalBorderingReading (heightValue wordDigit)
open TerminalBorderingWeights (removedCountAt removes_source_exponents)
open TerminalInterlacingWords (interlacingFormula wordBound)
open StandardArithmetic (eval_add eval_zero eval_succ holds_le)

open scoped BigOperators Fm

set_option autoImplicit false

variable {k : ℕ}

/-- The colex exponent is the sum of the contributions of the restored
last boxes, with the actual shortened heights and removal bits. -/
noncomputable def borderExponent (p w : PTm k) (e : Fin k → ℕ) : ℕ →₀ ℕ :=
  ∑ j : Fin (termValue (columnCount p) e),
    Finsupp.single (termValue (shorterHeight p w (num j.val)) e)
      (termValue (removed p w (num j.val)) e)

private theorem read_removed_le_one (p w : PTm k) (e : Fin k → ℕ) (j : ℕ) :
    termValue (removed p w (num j)) e ≤ 1 := by
  have hb := (holds_le _ _ e).1 (naturalTerms_sound (removed_le_one (Γ := []) p w (num j)) e (by simp))
  simpa only [one, eval_succ, eval_zero] using hb

private theorem short_eq_of_removed (p w : PTm k) (e : Fin k → ℕ) (j i : ℕ)
    (hb : termValue (removed p w (num j)) e ≠ 0) :
    termValue (shorterHeight p w (num j)) e = i ↔ heightValue p e j = i + 1 := by
  have oneBit : termValue (removed p w (num j)) e = 1 := by
    have := read_removed_le_one p w e j
    omega
  have shape := StandardArithmetic.eval_eq e (shorter_height_balance p w (num j))
  rw [eval_add, oneBit] at shape
  change termValue (shorterHeight p w (num j)) e + 1 = heightValue p e j at shape
  omega

/-- The resulting exponent at each position equals the corresponding
digit of the accepted interlacing word. -/
theorem read_borderExponent (p w : PTm k) (e : Fin k → ℕ)
    (bound : termValue w e < termValue (wordBound p) e)
    (admissible : naturalTerms.Holds (interlacingFormula p w) e) (i : ℕ) :
    borderExponent p w e i = wordDigit p w e i := by
  rw [← removes_source_exponents p w e bound admissible i]
  simp only [borderExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, removedCountAt]
  rw [Fin.sum_univ_eq_sum_range (fun j => if termValue (shorterHeight p w (num j)) e = i
    then termValue (removed p w (num j)) e else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hb : termValue (removed p w (num j)) e = 0
  · simp [hb]
  · simp only [short_eq_of_removed p w e j i hb]

/-- The original prefix minor product of the restored source rows has
the shortened product as its coefficient at the actual coded exponent. -/
theorem border_product_coefficient {Row R : Type} [DecidableEq Row] [CommRing R]
    (p w : PTm k) (e : Fin k → ℕ) (x : Row)
    (T : ∀ j : Fin (termValue (columnCount p) e),
      Fin (termValue (shorterHeight p w (num j.val)) e) → {a : Row // a ≠ x}) :
    HasLeadingTerm
      (rowExpansion x (∏ j : Fin (termValue (columnCount p) e),
        prefixMinor R (borderedRows (b := termValue (removed p w (num j.val)) e) x (T j))))
      (borderExponent p w e)
      (∏ j : Fin (termValue (columnCount p) e), prefixMinor R (T j)) :=
  bordered_prefix_minor_product x T fun j => read_removed_le_one p w e j.val

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingExponentReading
