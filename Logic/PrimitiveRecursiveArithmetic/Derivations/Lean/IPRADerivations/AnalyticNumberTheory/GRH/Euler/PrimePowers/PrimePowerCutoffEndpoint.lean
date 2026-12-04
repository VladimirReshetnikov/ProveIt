import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedDyadicTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedRankNumerals
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale

/-!
# Raw inequalities for the computed cutoff comparator

Read the literal comparator, pay the binary floors, and retain
the two raw-product directions at the original cutoffs. At numeral
inputs a supplied standard-model family of character estimates
gives closed proofs for the actual compiled comparator terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open PrimePowerComparator (comparatorProduct)
open PrimePowerCutoffTable (cutoffTable retainedCount)
open PrimePowerCutoffTableReading (read_cutoff_comparator)
open OneSidedCharacterTransfer (comparator comparator_positive HasCharacterBounds)
open OneSidedDyadicTransfer (dyadicDifference comparator_dyadic_bound)
open OneSidedReportScale (reportL)
open StandardArithmetic (eval_add eval_mul eval_pw eval_two eval_monus eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)

variable {n : ℕ}

/-- The exact divisor comparator at the computed cutoff. -/
def compiledComparator (m y : PTm n) : PTm n := comparatorProduct (cutoffTable y) m (retainedCount y)

/-- An integer budget for the comparator's dyadic difference before the
two extra units needed by the raw products. -/
def dyadicBudget (m n : ℕ) : ℕ := 45501*m*(Nat.sqrt n+1)*(reportL n)^2

private theorem floor_bound (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n)
    (h : HasCharacterBounds m n 6500 (reportL n : ℝ)) :
    |(dyadicDifference (comparator m (2*n)) (comparator m n) : ℝ)| ≤ dyadicBudget m n := by
  have hL : (1 : ℝ) ≤ reportL n := by exact_mod_cast Nat.succ_pos (Nat.log 2 (2*n))
  have sq : Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ)+1 := by
    have hl := Nat.lt_succ_sqrt n
    have hcast : (n : ℝ) < (Nat.sqrt n+1 : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast hl
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  refine (comparator_dyadic_bound m n (reportL n) hm hn hL h).trans ?_
  unfold dyadicBudget
  push_cast
  gcongr

private theorem raw_of_floors (X Y B : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (h : |(dyadicDifference X Y : ℝ)| ≤ B) :
    2*X ≤ Y^2*2^(B+2) ∧ Y^2 ≤ X*2^(B+2) := by
  let a := Nat.log 2 X
  let b := Nat.log 2 Y
  have hab : a ≤ 2*b+B := by
    have h' := (abs_le.1 h).2
    simp only [dyadicDifference, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h'
    have hh : (a : ℝ) ≤ 2*b+B := by dsimp only [a,b]; linarith
    exact_mod_cast hh
  have hba : 2*b ≤ a+B := by
    have h' := (abs_le.1 h).1
    simp only [dyadicDifference, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h'
    have hh : (2 : ℝ)*b ≤ a+B := by dsimp only [a,b]; linarith
    exact_mod_cast hh
  have ax := Nat.pow_log_le_self 2 hX.ne'
  have by' := Nat.pow_log_le_self 2 hY.ne'
  have xA := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) X
  have yB := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) Y
  constructor
  · calc
      2*X ≤ 2*2^(a+1) := Nat.mul_le_mul_left _ xA.le
      _ = 2^(a+2) := by rw [pow_succ 2 (a+1), Nat.mul_comm]
      _ ≤ 2^(2*b+B+2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hab _)
      _ = (2^b)^2*2^(B+2) := by rw [Nat.add_assoc, pow_add, Nat.mul_comm 2 b, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left by' _)
  · calc
      Y^2 ≤ (2^(b+1))^2 := Nat.pow_le_pow_left yB.le _
      _ = 2^(2*b+2) := by rw [← pow_mul]; congr 1; omega
      _ ≤ 2^(a+B+2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hba _)
      _ = 2^a*2^(B+2) := by rw [Nat.add_assoc, pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ ax

/-- An inequality between two closed terms can be proved from their exact
natural values by evaluating the truncated subtraction. -/
theorem prove_closed_le (X Y : PTm 0) (h : termValue X Fin.elim0 ≤ termValue Y Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] le X Y := by
  have eq : termValue (monus X Y) Fin.elim0 = termValue zero Fin.elim0 := by
    rw [eval_zero, eval_monus, Nat.sub_eq_zero_iff_le]
    exact h
  have checked := prove_eq_at_numerals _ _ Fin.elim0 eq
  have id : (fun i => num (Fin.elim0 i)) = (var : Fin 0 → PTm 0) := funext fun i => i.elim0
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] (monus X Y ≐ zero).subst _ at checked
  rw [id, Fm.subst_id] at checked
  exact checked

/-- The raw numerical comparator inequalities, with the exact cost used for
the two closed object instances. -/
theorem comparator_raw_bounds (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n)
    (h : HasCharacterBounds m n 6500 (reportL n : ℝ)) :
    let X := comparator m (2*n)
    let Y := comparator m n
    let B := dyadicBudget m n+2
    2*X ≤ Y^2*2^B ∧ Y^2 ≤ X*2^B :=
  raw_of_floors _ _ _ (comparator_positive m (2*n)) (comparator_positive m n)
    (floor_bound m n hm hn h)

/-- At every fixed pair of report cutoffs, the supplied character bounds
give both closed iPRA raw inequalities for the actual gcd comparator. -/
theorem prove_comparator_raw_at_numerals (m n₀ : ℕ) (hm : 0 < m) (hn : 100 ≤ n₀)
    (h : HasCharacterBounds m n₀ 6500 (reportL n₀ : ℝ)) :
    let X : PTm 0 := compiledComparator (num m) (num (2*n₀))
    let Y : PTm 0 := compiledComparator (num m) (num n₀)
    let B : PTm 0 := num (dyadicBudget m n₀+2)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] le (two*X) (pw Y two*pw two B) ⋏ le (pw Y two) (X*pw two B) := by
  let X : PTm 0 := compiledComparator (num m) (num (2*n₀))
  let Y : PTm 0 := compiledComparator (num m) (num n₀)
  let B : PTm 0 := num (dyadicBudget m n₀+2)
  have hX : termValue X Fin.elim0 = comparator m (2*n₀) := by
    simpa only [X, compiledComparator, eval_numeral] using read_cutoff_comparator (num m) (num (2*n₀)) Fin.elim0
  have hY : termValue Y Fin.elim0 = comparator m n₀ := by
    simpa only [Y, compiledComparator, eval_numeral] using read_cutoff_comparator (num m) (num n₀) Fin.elim0
  have bounds := comparator_raw_bounds m n₀ hm hn h
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] le (two*X) (pw Y two*pw two B) ⋏ le (pw Y two) (X*pw two B)
  refine .andI (prove_closed_le _ _ ?_) (prove_closed_le _ _ ?_)
  · simpa only [B, eval_mul, eval_pw, eval_two, hX, hY, eval_numeral] using bounds.1
  · simpa only [B, eval_mul, eval_pw, eval_two, hX, hY, eval_numeral] using bounds.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffEndpoint
