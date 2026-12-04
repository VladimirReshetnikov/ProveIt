import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Standard interpretation of the actual root weights

The standard natural-number model reads the two object-theory root tests
as the endpoints of a dyadic enclosure for `n ^ (−a/b)`. The same real
power occurs in the terms of Mathlib's Dirichlet L-series at `a/b`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RootWeightReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open StandardArithmetic (holds_le eval_pw eval_mul eval_succ eval_var eval_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm BigOperators Topology

/-- The ordinary natural-number evaluation of the original root-weight term. -/
def weight (K a b n : Nat) : Nat :=
  termValue (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) ![K, a, b, n]

private theorem weight_spec (K a b n : Nat) (hb : 0 < b) :
    let w := weight K a b n
    w ≤ 2 ^ K ∧ w ^ b * n ^ a ≤ 2 ^ (K * b) ∧
      (w < 2 ^ K → 2 ^ (K * b) < (w + 1) ^ b * n ^ a) := by
  let e : Fin 4 → Nat := ![K, a, b, n]
  let T := rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)
  have cap := (holds_le _ _ e).1 (naturalTerms_sound (rw_le (Γ := []) (var 0) (var 1) (var 2) (var 3)) e (by simp))
  have base : naturalTerms.Holds (le one (var 2)) e := (holds_le _ _ e).2 hb
  have lower := (holds_le _ _ e).1 (naturalTerms_sound
    (rw_spec_le (var 0) (var 1) (var 2) (var 3) (Prf.hyp0 : [le one (var 2)] ⊢[PRAAx] _)) e
    (fun _ hx => by simp only [List.mem_singleton] at hx; subst hx; exact base))
  have upper := naturalTerms_sound (.impI (rw_spec_gt (Γ := [lt T (pw two (var 0))])
    (var 0) (var 1) (var 2) (var 3) Prf.hyp0)) e (by simp)
  change naturalTerms.Holds (le (succ T) (pw two (var 0))) e →
    naturalTerms.Holds (le (succ (pw two (var 0 * var 2))) (pw (succ T) (var 2) * pw (var 3) (var 1))) e at upper
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_pw, eval_two, eval_var] at cap
    exact cap
  · simp only [eval_mul, eval_pw, eval_two, eval_var] at lower
    exact lower
  · intro h
    have before : termValue (succ T) e ≤ termValue (pw two (var 0)) e := by
      rw [eval_succ, eval_pw, eval_two, eval_var]
      exact h
    have bound := (holds_le _ _ e).1 (upper ((holds_le _ _ e).2 before))
    simp only [eval_pw, eval_mul, eval_succ, eval_var] at bound
    exact bound

private theorem power_test (K a b n j : Nat) (hb : 0 < b) :
    let x := (n : ℝ) ^ ((a : ℝ) / (b : ℝ))
    ((j : ℝ) * x) ^ b ≤ ((2 : ℝ) ^ K) ^ b ↔ j ^ b * n ^ a ≤ 2 ^ (K * b) := by
  let x := (n : ℝ) ^ ((a : ℝ) / (b : ℝ))
  have hx : x ^ b = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hb.ne'), Real.rpow_natCast]
  change ((j : ℝ) * x) ^ b ≤ ((2 : ℝ)^K)^b ↔ j^b * n^a ≤ 2^(K*b)
  rw [mul_pow, hx, ← pow_mul]
  exact_mod_cast (Iff.rfl : j ^ b * n ^ a ≤ 2 ^ (K * b) ↔ j ^ b * n ^ a ≤ 2 ^ (K * b))

/-- The actual root term divided by `2^K` is the lower dyadic endpoint for `n^(-a/b)`. -/
theorem rootWeight_encloses (K a b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    let s := (a : ℝ) / (b : ℝ)
    let w := (weight K a b n : ℝ)
    let D := (2 : ℝ) ^ K
    w / D ≤ (n : ℝ) ^ (-s) ∧ (n : ℝ) ^ (-s) < (w + 1) / D := by
  let s := (a : ℝ) / (b : ℝ)
  let x := (n : ℝ) ^ s
  let w := weight K a b n
  let D := (2 : ℝ) ^ K
  have hx : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hD : 0 < D := by positivity
  have hspec := weight_spec K a b n hb
  change (w : ℝ) / D ≤ (n : ℝ)^(-s) ∧ (n : ℝ)^(-s) < ((w : ℝ) + 1) / D
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n)]
  constructor
  · refine (div_le_iff₀ hD).2 ?_
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hx).2
    exact (pow_le_pow_iff_left₀ (by positivity) hD.le hb.ne').1 ((power_test K a b n w hb).2 hspec.2.1)
  · rcases _root_.lt_or_eq_of_le hspec.1 with hlt | heq
    · refine (lt_div_iff₀ hD).2 ?_
      rw [inv_mul_eq_div]
      apply (div_lt_iff₀ hx).2
      apply (pow_lt_pow_iff_left₀ hD.le (by positivity) hb.ne').1
      apply lt_of_not_ge
      have fail := hspec.2.2 hlt
      intro h
      apply (not_le_of_gt fail) ((power_test K a b n (w + 1) hb).1 ?_)
      change (((w + 1 : Nat) : ℝ) * x)^b ≤ D^b
      simpa only [Nat.cast_add, Nat.cast_one] using h
    · have atLeastOne : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn) (by positivity : 0 ≤ s)
      have cap : (w : ℝ) = D := by
        change (w : ℝ) = (2 : ℝ)^K
        exact_mod_cast heq
      refine (lt_div_iff₀ hD).2 ?_
      rw [inv_mul_eq_div]
      apply (div_lt_iff₀ hx).2
      rw [cap]
      exact _root_.lt_of_lt_of_le (by linarith : D < D + 1) (le_mul_of_one_le_right (by positivity) atLeastOne)

/-- Each literal Mathlib L-series term at the positive rational exponent is approximated by the actual root weight. -/
theorem lSeries_term_error (f : Nat → ℂ) (K a b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    let s := (a : ℝ) / (b : ℝ)
    ‖LSeries.term f (s : ℂ) n - f n * (((weight K a b n : ℝ) / (2 : ℝ) ^ K : ℝ) : ℂ)‖ ≤
      ‖f n‖ / (2 : ℝ) ^ K := by
  let s := (a : ℝ) / (b : ℝ)
  let D := (2 : ℝ) ^ K
  let w := (weight K a b n : ℝ)
  have key : (↑((n : ℝ) ^ (-s)) : ℂ) = ((n : ℂ) ^ (s : ℂ))⁻¹ := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    simp
  have h := rootWeight_encloses K a b n hb hn
  change ‖LSeries.term f (s : ℂ) n - f n * ((w / D : ℝ) : ℂ)‖ ≤ ‖f n‖ / D
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← key, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.1), div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have upper := h.2.le
  rw [add_div, one_div] at upper
  exact sub_le_iff_le_add'.2 upper

/-- The finite Dirichlet sum using the normalized outputs of the actual root-weight term. -/
noncomputable def roundedPrefix (f : Nat → ℂ) (N K a b : Nat) : ℂ :=
  ∑ i ∈ Finset.range N, f (i + 1) * (((weight K a b (i + 1) : ℝ) / (2 : ℝ)^K : ℝ) : ℂ)

/-- The rounding cost for a finite sum with coefficients of norm at most one. -/
theorem prefix_error (f : Nat → ℂ) (N K a b : Nat) (hb : 0 < b) (hf : ∀ n, ‖f n‖ ≤ 1) :
    let s := (a : ℝ) / (b : ℝ)
    ‖(∑ i ∈ Finset.range N, LSeries.term f (s : ℂ) (i + 1)) - roundedPrefix f N K a b‖ ≤
      (N : ℝ) / (2 : ℝ)^K := by
  let s := (a : ℝ) / (b : ℝ)
  change ‖(∑ i ∈ Finset.range N, LSeries.term f (s : ℂ) (i+1)) - roundedPrefix f N K a b‖ ≤
    (N : ℝ) / (2 : ℝ)^K
  rw [roundedPrefix, ← Finset.sum_sub_distrib]
  apply _root_.le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1 : ℝ) / (2 : ℝ)^K :=
      Finset.sum_le_sum fun i _ => (lSeries_term_error f K a b (i + 1) hb (Nat.succ_pos i)).trans
        (div_le_div_of_nonneg_right (hf _) (by positivity))
    _ = (N : ℝ) / (2 : ℝ)^K := by simp [div_eq_mul_inv]

open Filter in
/-- Rounding the Dirichlet terms and using the dyadic cutoff preserves the ordered limit. -/
theorem roundedPrefix_tendsto_of_ordered (f : Nat → ℂ) (a b : Nat) (hb : 0 < b)
    (hf : ∀ n, ‖f n‖ ≤ 1) {l : ℂ}
    (hseries : Tendsto (fun n => ∑ i ∈ Finset.range n,
      LSeries.term f (Complex.ofReal ((a : ℝ) / (b : ℝ))) (i + 1)) atTop (𝓝 l)) :
    Tendsto (fun t : Nat => roundedPrefix f (2^(b*t)) (b*t+t) a b) atTop (𝓝 l) := by
  let cutoff (t : Nat) := 2^(b*t)
  let exactPrefix (t : Nat) :=
    ∑ i ∈ Finset.range (cutoff t), LSeries.term f (Complex.ofReal ((a : ℝ) / (b : ℝ))) (i + 1)
  have hcut : Tendsto cutoff atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) tendsto_id
    have h := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hb)
    rw [Nat.one_mul] at h
    exact h.trans Nat.lt_two_pow_self.le
  have hround (t : Nat) : ‖exactPrefix t - roundedPrefix f (cutoff t) (b*t+t) a b‖ ≤
      (1 : ℝ) / (2 : ℝ)^t := by
    refine (prefix_error f (cutoff t) (b*t+t) a b hb hf).trans_eq ?_
    simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  have vanish : Tendsto (fun t : Nat => (1 : ℝ) / (2 : ℝ)^t) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num))
  have herror : Tendsto (fun t => exactPrefix t - roundedPrefix f (cutoff t) (b*t+t) a b) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hround vanish)
  have hlim : Tendsto exactPrefix atTop (𝓝 l) := hseries.comp hcut
  simpa only [sub_sub_cancel, sub_zero, cutoff] using hlim.sub herror

open Filter in
/-- In the absolute-convergence region, the dyadic root-weight prefixes converge to the original L-function. -/
theorem roundedPrefix_tendsto_LFunction {q : Nat} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : Nat) (hb : 0 < b) (hs : 1 < (a : ℝ) / (b : ℝ)) :
    let u := (a : ℝ) / (b : ℝ)
    Tendsto (fun t : Nat => roundedPrefix (χ ·) (2^(b*t)) (b*t+t) a b) atTop
      (𝓝 (χ.LFunction (u : ℂ))) := by
  let s : ℂ := ((a : ℝ) / (b : ℝ) : ℝ)
  have hr : 1 < s.re := by simpa [s] using hs
  refine roundedPrefix_tendsto_of_ordered (χ ·) a b hb (fun n => χ.norm_le_one n) ?_
  change Tendsto (fun n => ∑ i ∈ Finset.range n, LSeries.term (χ ·) s (i + 1))
    atTop (𝓝 (χ.LFunction s))
  rw [χ.LFunction_eq_LSeries hr]
  refine ((χ.LSeriesSummable_of_one_lt_re hr).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
  rw [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, _root_.add_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RootWeightReading
