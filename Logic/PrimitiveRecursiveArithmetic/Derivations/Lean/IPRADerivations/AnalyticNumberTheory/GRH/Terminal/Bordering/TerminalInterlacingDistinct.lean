import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRecursiveSourceFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingExponentReading

/-! # Distinct branches have distinct source exponents -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingDistinct

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open TerminalBorderingColumns (exponentRadix heightBound)
open TerminalBorderingReading (wordDigit)
open TerminalBorderingExponentReading (borderExponent read_borderExponent)
open TerminalRecursiveSourceFamily (Branch assignment value branchWord branch_bound branch_admissible)
open TerminalInterlacingWords (wordBound interlacingCount interlacing_words_increasing)
open StandardArithmetic (eval_pw eval_succ holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm

set_option autoImplicit false

private theorem equal_of_digits {B : ℕ} (pos : 0 < B) (L : ℕ) {a b : ℕ}
    (ha : a < B ^ L) (hb : b < B ^ L) (eq : ∀ i < L, a / B ^ i % B = b / B ^ i % B) :
    a = b := by
  induction L generalizing a b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at ha hb
    exact ha.trans hb.symm
  | succ L ih =>
    have ra : a / B < B ^ L := (Nat.div_lt_iff_lt_mul pos).2 (by simpa only [pow_succ] using ha)
    have rb : b / B < B ^ L := (Nat.div_lt_iff_lt_mul pos).2 (by simpa only [pow_succ] using hb)
    have same_high : a / B = b / B := ih ra rb fun i hi => by
      have same := eq i.succ (Nat.succ_lt_succ hi)
      change a / B ^ (i + 1) % B = b / B ^ (i + 1) % B at same
      rw [_root_.pow_succ' B i] at same
      simpa only [Nat.div_div_eq_div_mul] using same
    have same_low : a % B = b % B := by
      simpa only [pow_zero, Nat.div_one] using eq 0 (Nat.zero_lt_succ L)
    calc
      a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
      _ = _ := by rw [same_high, same_low, Nat.div_add_mod]

theorem branch_word_strictMono (p : PTm 0) :
    StrictMono (fun b : Branch p => value (branchWord p b)) := by
  intro a b hab
  have habVal : a.val < b.val := hab
  have prf : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      lt (num a.val) (num b.val) ⟶ lt (num b.val) (interlacingCount p) ⟶
        lt (branchWord p a) (branchWord p b) :=
    .impI (.impI (interlacing_words_increasing p (num a.val) (num b.val) Prf.hyp1 Prf.hyp0))
  exact (holds_lt _ _ assignment).1 (naturalTerms_sound prf assignment (by simp)
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using habVal))
    ((holds_lt _ _ assignment).2 (by simpa only [eval_numeral] using b.isLt)))

/-- No two retained ordinals have the same full source exponent. -/
theorem branch_exponent_injective (p : PTm 0) :
    Function.Injective (fun b : Branch p => borderExponent p (branchWord p b) assignment) := by
  intro a b same
  apply (branch_word_strictMono p).injective
  have top (j : Branch p) : value (branchWord p j) < value (exponentRadix p) ^ value (heightBound p) := by
    simpa only [value, wordBound, eval_pw] using branch_bound p j
  have pos : 0 < value (exponentRadix p) := by simp [value, exponentRadix, eval_succ]
  refine equal_of_digits pos _ (top a) (top b) fun i _ => ?_
  change wordDigit p (branchWord p a) assignment i = wordDigit p (branchWord p b) assignment i
  rw [← read_borderExponent p _ assignment (branch_bound p a) (branch_admissible p a),
    ← read_borderExponent p _ assignment (branch_bound p b) (branch_admissible p b)]
  exact congrArg (fun f : ℕ →₀ ℕ => f i) same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingDistinct
