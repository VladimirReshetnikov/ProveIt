import Lib.Analytic.SignedLaplaceCutoff
import New.Reduction.Zeros.PrimeError

/-!
# Signed cutoffs for the smoothed prime remainder

The centered logarithmic derivative is analytic at one. After removing the denominator, its
successive derivatives give the Laplace moments of the remainder at small positive rates.
The moment bound gives a common cutoff in `[A, A²]` for the two moduli.
-/

noncomputable section
open Complex Filter MeasureTheory Nat Real Topology Set

namespace New

/-- The locally holomorphic extension of the centered transform, restricted to positive rates. -/
private theorem exists_analyticAt_centered_transform (d q : ℕ) [Fact d.Prime] [NeZero q] :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      H z = (logDerivMean d q (1 + z) / (1 + z) - logDerivMean d q 1) / z := by
  let F (z : ℂ) := logDerivMean d q (1 + z) / (1 + z)
  have ha : AnalyticAt ℂ (logDerivMean d q) (1 + (0 : ℂ)) :=
    analyticAt_logDerivMean_of_one_le_re d q (by simp)
  have hF : AnalyticAt ℂ F 0 := (ha.comp (by fun_prop)).div (by fun_prop) (by simp)
  obtain ⟨H, hH, h⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 1
  refine ⟨H, hH, ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hz
  have hz' : z ≠ 0 := hz
  simp [F] at h
  rw [eq_div_iff hz']
  linear_combination - h

private lemma primeRemainder_hasAnalyticLaplaceGerm {d q : ℕ} [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hcop : q.Coprime d) :
    HasAnalyticLaplaceGerm (fun v ↦ primeRemainder d q (rexp v)) := by
  obtain ⟨H, hH, h⟩ := exists_analyticAt_centered_transform d q
  refine ⟨H, hH, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h] with z h hz
  have hne : z ≠ 0 := by rintro rfl; simp at hz
  have hs : 1 < (1 + z).re := by simpa using hz
  rw [h hne]
  have hden : 1 + z - 1 = z := by ring
  have hexp : 1 - (1 + z) = -z := by ring
  simpa only [ofReal_re_logDerivMean_one hd hcop, hden, hexp] using
    (integral_primeRemainder hd hcop hs).symm

/-- A fixed Laplace moment selects a favorable signed cutoff, uniformly for the frozen place ratio. -/
lemma eventually_exists_primeRemainder_signed_window {d q : ℕ} [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hcop : q.Coprime d) (b : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ c, 0 ≤ c → c ≤ A ^ 6 →
    ∃ v ∈ Icc A (A ^ 2), primeRemainder d q (rexp v) - c * primeRemainder d 1 (rexp v) ≤ 1 / A ^ b := by
  let C (k : ℕ) [NeZero k] := 5 + |(logDerivMean d k 1).re|
  have hg (k : ℕ) [NeZero k] (v : ℝ) (hv : 0 ≤ v) :
      |primeRemainder d k (rexp v)| ≤ C k * (1 + v) := by
    apply (abs_primeRemainder_exp_le_linear d k hv).trans
    dsimp [C]
    nlinarith [mul_nonneg (abs_nonneg (logDerivMean d k 1).re) hv]
  have h := eventually_exists_signed_gammaWindow (C := max (C q) (C 1)) (by dsimp [C]; positivity)
    (by fun_prop [primeRemainder, lambdaKSum]) (by fun_prop [primeRemainder, lambdaKSum])
    (fun v hv ↦ (hg q v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun v hv ↦ (hg 1 v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (primeRemainder_hasAnalyticLaplaceGerm hd hcop) (primeRemainder_hasAnalyticLaplaceGerm hd d.coprime_one_left) (2 * b)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (0 : ℝ)] with A h hA
  simpa only [show 12 = 2 * 6 by decide, show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hA] using h

end New
