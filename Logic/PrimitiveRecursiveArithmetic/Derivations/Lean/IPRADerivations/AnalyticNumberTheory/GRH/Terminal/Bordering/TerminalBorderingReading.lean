import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalInterlacingWords
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading

/-!
# The arithmetic of the interlacing source groups

A difference of two consecutive source column weights counts columns
of exactly the corresponding height in the eliminated row's colour.
The compiled test reads as this condition in the standard model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingReading

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms naturalTerms_sound termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open StandardArithmetic (eval_succ eval_zero eval_add eval_mul eval_monus eval_pw eval_rem
  eval_quo eval_inst2 eval_sumF holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalBorderingColumns
  (colourAt heightAt activeColour columnCount heightBound exponentRadix exponentDigit heightHit
    heightCount height_hit_body_at removed shorterHeight shorterHeights shorter_height_at
    subst_columnCount subst_heightBound subst_exponentDigit subst_heightCount)
open TerminalInterlacingWords
  (interlacingFormula interlacingSyntax wordBound interlacingWords interlacingCount retained_word_bound retained_interlacing)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 250000

variable {k : ℕ}

theorem read_eqb (a b : PTm k) (e : Fin k → ℕ) :
    termValue (eqb a b) e = if termValue a e = termValue b e then 1 else 0 := by
  simp only [eqb, eval_monus, eval_add, eval_succ, eval_zero]
  split <;> omega

theorem read_sg (a : PTm k) (e : Fin k → ℕ) :
    termValue (sg a) e = if termValue a e = 0 then 0 else 1 := by
  simp only [sg, eval_monus, eval_succ, eval_zero]
  split <;> omega

def colourValue (p : PTm k) (e : Fin k → ℕ) (j : ℕ) : ℕ :=
  termValue (colourAt p (num j)) e

def heightValue (p : PTm k) (e : Fin k → ℕ) (j : ℕ) : ℕ :=
  termValue (heightAt p (num j)) e

/-- Count exactly one height group in the first `J` columns. -/
def exactHeightCount (p : PTm k) (e : Fin k → ℕ) (h J : ℕ) : ℕ :=
  ∑ j ∈ Finset.range J,
    if colourValue p e j = termValue (activeColour p) e ∧ heightValue p e j = h then 1 else 0

/-- The value at index `i` of the original weight for the eliminated row's colour. -/
def tallerCount (p : PTm k) (e : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (termValue (columnCount p) e),
    if colourValue p e j = termValue (activeColour p) e ∧ i < heightValue p e j then 1 else 0

theorem read_height_count (p h J : PTm k) (e : Fin k → ℕ) :
    termValue (heightCount p h J) e = exactHeightCount p e (termValue h e) (termValue J e) := by
  rw [heightCount, eval_sumF, exactHeightCount]
  apply Finset.sum_congr rfl
  intro j _
  have read := StandardArithmetic.eval_eq e (height_hit_body_at p h (num j))
  rw [eval_inst2, eval_numeral] at read
  rw [read, heightHit, eval_mul, read_eqb, read_eqb]
  change (if colourValue p e j = _ then 1 else 0) * (if heightValue p e j = _ then 1 else 0) = _
  by_cases hc : colourValue p e j = termValue (activeColour p) e <;>
    by_cases hh : heightValue p e j = termValue h e <;> simp [hc, hh]

private theorem taller_count_succ (p : PTm k) (e : Fin k → ℕ) (i : ℕ) :
    tallerCount p e i = tallerCount p e (i + 1) +
      exactHeightCount p e (i + 1) (termValue (columnCount p) e) := by
  rw [tallerCount, tallerCount, exactHeightCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hc : colourValue p e j = termValue (activeColour p) e
  · simp only [hc, true_and]
    split <;> split <;> split <;> omega
  · simp [hc]

/-- The consecutive weight difference in the source definition of interlacing. -/
theorem weight_difference (p : PTm k) (e : Fin k → ℕ) (i : ℕ) :
    tallerCount p e i - tallerCount p e (i + 1) =
      exactHeightCount p e (i + 1) (termValue (columnCount p) e) := by
  rw [taller_count_succ p e i]
  omega

/-- Standard reading of the exponent word at a natural position. -/
def wordDigit (p w : PTm k) (e : Fin k → ℕ) (i : ℕ) : ℕ :=
  termValue w e / (termValue (exponentRadix p) e ^ i) % termValue (exponentRadix p) e

theorem read_exponent_digit (p w i : PTm k) (e : Fin k → ℕ) :
    termValue (exponentDigit p w i) e = wordDigit p w e (termValue i e) := by
  have base : 0 < termValue (exponentRadix p) e := by simp [exponentRadix, eval_succ]
  have power : 0 < termValue (pw (exponentRadix p) i) e := by
    rw [eval_pw]
    exact Nat.pow_pos base
  rw [exponentDigit, digit, eval_rem _ _ _ base, eval_quo _ _ _ power, eval_pw]
  rfl

private theorem holds_numeral_inst (A : Fm PTm (k + 1)) (e : Fin k → ℕ) (i : ℕ) :
    naturalTerms.Holds (A.subst (Syn.inst (num i))) e ↔
      naturalTerms.Holds A (Fin.cases i e) := by
  rw [TermModel.holds_subst]
  have a : (fun j => naturalTerms.eval (Syn.inst (num i) j) e) = Fin.cases i e := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cases_zero, Syn.inst_zero, naturalTerms, eval_numeral]
    · rfl
  rw [a]

theorem read_interlacing_formula (p w : PTm k) (e : Fin k → ℕ) :
    naturalTerms.Holds (interlacingFormula p w) e ↔
      ∀ i < termValue (heightBound p) e,
        wordDigit p w e i ≤ exactHeightCount p e (i + 1) (termValue (columnCount p) e) := by
  change (∀ i, naturalTerms.Holds (lt (var 0) (Syn.shift (heightBound p))) (Fin.cases i e) →
    naturalTerms.Holds (le (exponentDigit (Syn.shift p) (Syn.shift w) (var 0))
      (heightCount (Syn.shift p) (succ (var 0)) (Syn.shift (columnCount p)))) (Fin.cases i e)) ↔ _
  have inside (i : ℕ) :
      naturalTerms.Holds (lt (var 0) (Syn.shift (heightBound p))) (Fin.cases i e) ↔
        i < termValue (heightBound p) e := by
    rw [← holds_numeral_inst]
    simp only [subst_lt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, holds_lt, eval_numeral]
  have grade (i : ℕ) :
      naturalTerms.Holds (le (exponentDigit (Syn.shift p) (Syn.shift w) (var 0))
        (heightCount (Syn.shift p) (succ (var 0)) (Syn.shift (columnCount p)))) (Fin.cases i e) ↔
      wordDigit p w e i ≤ exactHeightCount p e (i + 1) (termValue (columnCount p) e) := by
    rw [← holds_numeral_inst]
    simp only [subst_le, subst_exponentDigit, subst_heightCount, Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, holds_le, read_exponent_digit,
      read_height_count, eval_succ, eval_numeral]
  simp only [inside, grade]

/-- A bounded word has no nonzero digits beyond its height horizon. -/
theorem digit_beyond_height (p w : PTm k) (e : Fin k → ℕ)
    (bound : termValue w e < termValue (wordBound p) e)
    (i : ℕ) (outside : termValue (heightBound p) e ≤ i) : wordDigit p w e i = 0 := by
  rw [wordBound, eval_pw] at bound
  have pos : 0 < termValue (exponentRadix p) e := by simp [exponentRadix, eval_succ]
  have lt : termValue w e < termValue (exponentRadix p) e ^ i :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right pos outside)
  simp only [wordDigit, Nat.div_eq_of_lt lt, Nat.zero_mod]

/-- Below the word bound, the exact iPRA assertion reads as the original
interlacing inequality at every natural exponent position. -/
theorem read_source_interlacing (p w : PTm k) (e : Fin k → ℕ)
    (bound : termValue w e < termValue (wordBound p) e) :
    naturalTerms.Holds (interlacingFormula p w) e ↔
      ∀ i, wordDigit p w e i ≤ tallerCount p e i - tallerCount p e (i + 1) := by
  rw [read_interlacing_formula]
  simp only [weight_difference]
  constructor
  · intro h i
    by_cases hi : i < termValue (heightBound p) e
    · exact h i hi
    · rw [digit_beyond_height p w e bound i (Nat.le_of_not_gt hi)]
      exact Nat.zero_le _
  · intro h i _
    exact h i

/-- The deterministic source subset is determined by the matching prefix count. -/
def removalValue (p w : PTm k) (e : Fin k → ℕ) (j : ℕ) : ℕ :=
  let h := heightValue p e j
  if 0 < h ∧ colourValue p e j = termValue (activeColour p) e ∧
      exactHeightCount p e h j < wordDigit p w e (h - 1) then 1 else 0

theorem read_removed (p w : PTm k) (e : Fin k → ℕ) (j : ℕ) :
    termValue (removed p w (num j)) e = removalValue p w e j := by
  simp only [removed, eval_mul]
  rw [read_sg, read_eqb, read_sg]
  simp only [eval_monus, Nat.sub_eq_zero_iff_le, read_exponent_digit, read_height_count,
    eval_succ, eval_zero, eval_numeral]
  let h := heightValue p e j
  let t := termValue (activeColour p) e
  let rank := exactHeightCount p e h j
  let amount := wordDigit p w e (h - 1)
  change (if h = 0 then 0 else 1) * (if colourValue p e j = t then 1 else 0) *
    (if amount ≤ rank then 0 else 1) =
      if 0 < h ∧ colourValue p e j = t ∧ rank < amount then 1 else 0
  by_cases hz : h = 0
  · simp [hz]
  · have hp : 0 < h := Nat.pos_of_ne_zero hz
    by_cases hc : colourValue p e j = t
    · by_cases hr : rank < amount
      · simp [hz, hp, hc, hr, Nat.not_le_of_gt hr]
      · simp [hz, hc, hr, Nat.le_of_not_gt hr]
    · simp [hz, hc]

/-- Read the literal shortened-height sequence at an in-range column. -/
theorem read_shorter_height (p w : PTm k) (e : Fin k → ℕ) (j : Fin (termValue (columnCount p) e)) :
    termValue (entry (shorterHeights p w) (num j.val)) e =
      heightValue p e j.val - removalValue p w e j.val := by
  have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num j.val) (columnCount p) ⟶
      entry (shorterHeights p w) (num j.val) ≐ shorterHeight p w (num j.val) :=
    .impI (shorter_height_at p w (num j.val) Prf.hyp0)
  have bound : naturalTerms.Holds (lt (num j.val) (columnCount p)) e :=
    (holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt)
  have read := naturalTerms_sound proof e (by simp) bound
  change termValue (entry (shorterHeights p w) (num j.val)) e =
    termValue (shorterHeight p w (num j.val)) e at read
  simpa only [shorterHeight, eval_monus, read_removed, heightValue] using read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingReading
