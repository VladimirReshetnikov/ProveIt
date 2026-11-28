import Lib.Analytic.PrimeNumberTheorem.Tauberian
import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
import New.Reduction.Zeros.PrimeError

/-!
# The prime number theorem for the remainders `R_q`

Let `d` be prime and `q ≥ 1`. Chebyshev's bound and the variation of the individual nonnegative
prime weights give a Lipschitz estimate for `v ↦ primeRemainder d q (exp v)`. For odd `d`
coprime to `q`, the Tauberian theorem then gives the eventual bound
`53 exp(-(log x)^(1/27) / 3)`. In particular the remainder saves every power of `log x` and
tends to zero, which determines its constant term.

Notions from other files:
* `lambdaKResidueClass d q n` is `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q`, and `0` for other
  `n`.
* `entireL ψ` is `L(s, ψ)`, multiplied by `s - 1` if `ψ` is principal; `quadTwist ψ d` is the
  product of `ψ` and the Legendre symbol `(·/d)`.
* `logDerivMean d q` is the function `G_q` that continues `∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`
  when `d` is odd and prime to `q`.
* `primeRemainder d q y` is `R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q` with
  `c_q = re G_q(1)`.

## Relation to the literature

Known result: Prime number theorem in arithmetic progressions with an error term that saves every
power of the logarithm. It is a case of the Siegel–Walfisz theorem. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Cor. 11.19. Form here: the modulus is fixed, and the count is
the smoothed sum `∑_{n ≤ y} λ(n) (1/n - 1/y)` over the prime powers `n ≡ 1` mod `q`; for `d ≡ 3` mod
`4` the primes that split in `ℚ(√-d)` have weight zero.
-/

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real Topology

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- Chebyshev's bound with a round constant: `∑_{n ≤ z} Λ(n) ≤ 6 z` for `z ≥ 0`. -/
lemma sum_Icc_vonMangoldt_le_six_mul {z : ℝ} (hz : 0 ≤ z) : ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n ≤ 6 * z :=
  calc ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n = Chebyshev.psi z := (Chebyshev.psi_eq_sum_Icc z).symm
    _ ≤ (Real.log 4 + 4) * z := Chebyshev.psi_le_const_mul_self hz
    _ ≤ 6 * z := by gcongr; linarith [log_four_eq, log_two_lt_d9]

/-- On raising the cutoff, every prime weight increases by at most the change in
the reciprocal cutoff. Only the logarithmic centering can decrease the remainder. -/
lemma primeRemainder_sub_bounds {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    -((z - y) / y) ≤ primeRemainder d q z - primeRemainder d q y ∧
      primeRemainder d q z - primeRemainder d q y ≤ 12 * ((z - y) / y) := by
  have hz := hy.trans_le hyz
  have hδ := sub_nonneg.mpr (one_div_le_one_div_of_le hy hyz)
  let T := Icc 1 ⌊z⌋₊
  have step (n : ℕ) :
      (1 / n - 1 / z : ℝ)⁺ - (1 / n - 1 / y : ℝ)⁺ ∈ Set.Icc 0 (1 / y - 1 / z) := by
    simp only [posPart_def]
    constructor <;> grind
  have h_nonneg : 0 ≤ ∑ n ∈ T, lambdaKResidueClass d q n *
      ((1 / n - 1 / z : ℝ)⁺ - (1 / n - 1 / y : ℝ)⁺) :=
    sum_nonneg fun n _ ↦ mul_nonneg (lambdaKResidueClass_nonneg d q n) (step n).1
  have h_mass : ∑ n ∈ T, lambdaKResidueClass d q n ≤ 12 * z := calc
    _ ≤ ∑ n ∈ Icc 0 ⌊z⌋₊, 2 * Λ n := by
      apply (sum_le_sum fun n _ ↦ lambdaKResidueClass_le_two_mul_vonMangoldt (d := d) (q := q) n).trans
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide)) fun n _ _ ↦ by positivity
    _ ≤ 2 * (6 * z) := by rw [← mul_sum]; gcongr; exact sum_Icc_vonMangoldt_le_six_mul hz.le
    _ = _ := by ring
  have h_upper : ∑ n ∈ T, lambdaKResidueClass d q n *
      ((1 / n - 1 / z : ℝ)⁺ - (1 / n - 1 / y : ℝ)⁺) ≤ 12 * ((z - y) / y) := calc
    _ ≤ ∑ n ∈ T, lambdaKResidueClass d q n * (1 / y - 1 / z) :=
      sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (step n).2 (lambdaKResidueClass_nonneg d q n)
    _ ≤ (12 * z) * (1 / y - 1 / z) := by rw [← sum_mul]; gcongr
    _ = _ := by field
  have h_log := log_le_log hy hyz
  have h_log_upper : (Real.log z - Real.log y) / q.totient ≤ (z - y) / y := calc
    _ ≤ Real.log z - Real.log y := div_le_self (sub_nonneg.mpr h_log) (mod_cast Nat.totient_pos.2 (NeZero.pos q))
    _ = Real.log (z / y) := (log_div hz.ne' hy.ne').symm
    _ ≤ z / y - 1 := log_le_sub_one_of_pos (div_pos hz hy)
    _ = _ := by field
  rw [primeRemainder_eq_sum_posPart hz le_rfl, primeRemainder_eq_sum_posPart hy (Nat.floor_mono hyz)]
  simp only [mul_sub, sum_sub_distrib, T] at h_nonneg h_upper
  have h_log_zero : 0 ≤ (Real.log z - Real.log y) / q.totient := by positivity
  rw [sub_div] at h_log_zero h_log_upper
  constructor <;> linarith only [h_nonneg, h_upper, h_log_zero, h_log_upper]

/-- Let `d` be a prime and `q ≠ 0`, and let `λ(n) = lambdaKResidueClass d q n` be `Λ(n) (1 - (n/d))`
for `n ≡ 1` mod `q` and `0` otherwise. The remainder `R_q = primeRemainder d q`, that is
`R_q(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`, varies slowly:
`|R_q(z) - R_q(y)| ≤ 13 (z - y) / y` for `1 ≤ y ≤ z`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  obtain ⟨h_lower, h_upper⟩ := primeRemainder_sub_bounds (d := d) (q := q) (one_pos.trans_le hy) hyz
  have hδ := div_nonneg (sub_nonneg.mpr hyz) (zero_le_one.trans hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Let `d` be a prime and `q ≠ 0`. In the variable `v = log y` the remainder
`R_q = primeRemainder d q` is Lipschitz: `|R_q(e^v) - R_q(e^u)| ≤ 26 (v - u)` for
`0 ≤ u ≤ v ≤ u + 1`. -/
lemma abs_primeRemainder_exp_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 26 * (v - u) := by
  have h_abs : |v - u| = v - u := abs_of_nonneg (sub_nonneg.2 huv)
  have h_exp : rexp (v - u) - 1 ≤ 2 * (v - u) := by
    linarith [abs_le.1 (abs_exp_sub_one_le (x := v - u) (by linarith))]
  calc |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 13 *
         ((rexp v - rexp u) / rexp u) :=
        abs_primeRemainder_sub_le (one_le_exp hu) (exp_le_exp.2 huv)
    _ = 13 * (rexp (v - u) - 1) := by simp [Real.exp_sub, field]
    _ ≤ 26 * (v - u) := by linarith

/-- For a character `ψ` mod `q` let `L_ψ = entireL ψ` be `L(s, ψ)`, times `s - 1` if `ψ` is
principal, and let `ψ' = quadTwist ψ d` be `ψ (·/d)`. The function `logDerivMean d q`, that is
`(∑_ψ (logDeriv L_ψ' - logDeriv L_ψ) - 1) / φ(q)`, is analytic at every point where no `L_ψ` and no
`L_ψ'` vanishes. -/
lemma analyticAt_logDerivMean {s : ℂ} (h_char : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  unfold logDerivMean
  fun_prop (disch := simp only [h_char, h_twist, ne_eq, not_false_eq_true]) [logDeriv]

/-- For a character `ψ` mod `q` let `L_ψ = entireL ψ` be `L(s, ψ)`, times `s - 1` if `ψ` is
principal, and let `ψ' = quadTwist ψ d` be `ψ (·/d)`. If all `logDeriv L_ψ` and `logDeriv L_ψ'` have
norm at most `C` at `s`, then `logDerivMean d q = (∑_ψ (logDeriv L_ψ' - logDeriv L_ψ) - 1) / φ(q)`
has norm at most `2 C N + 1` at `s`, where `N` is the number of characters mod `q`. -/
lemma norm_logDerivMean_le {s : ℂ} {C : ℝ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL ψ) s‖ ≤ C)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ C) :
    ‖logDerivMean d q s‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) + 1 := by
  have h_sum : ‖∑ ψ : DirichletCharacter ℂ q, (logDeriv (entireL (quadTwist ψ d)) s -
      logDeriv (entireL ψ) s)‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) :=
    (norm_sum_le_of_le univ fun ψ _ ↦ norm_sub_le_of_le (h_twist ψ) (h_char ψ)).trans_eq
      (by simp [← two_mul])
  rw [logDerivMean, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (mod_cast totient_pos.2 (NeZero.pos q))).trans
    (norm_sub_le_of_le h_sum norm_one.le)

/-- Let `d` be a prime and `q ≠ 0`. Let `G_q = logDerivMean d q` be the mean over the characters `ψ`
mod `q` of the logarithmic derivatives of `L(s, ψ (·/d)) / L(s, ψ)`, less `1 / φ(q)`; here the
`L`-function of a principal character is multiplied by `s - 1`. For all large `l` the function
`G_q(s) / s` is holomorphic and of norm at most `l²⁶` on `re s ≥ 1 - l⁻²⁶`, `|s| ≤ e^l`. -/
lemma eventually_norm_logDerivMean_div_le : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
  -- The region lies in the zero-free regions `re s ≥ 1 - l⁻²⁵` of the finitely many `L`-functions;
  -- the exponent `26` in place of `25` absorbs the constants.
  set N : ℝ := (Fintype.card (DirichletCharacter ℂ q) : ℝ)
  have h_char : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL ψ s ≠ 0 ∧ ‖logDeriv (entireL ψ) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 eventually_norm_logDeriv_entireL_le
  have h_twist : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL (quadTwist ψ d) s ≠ 0 ∧ ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 fun ψ ↦ eventually_norm_logDeriv_entireL_le (quadTwist ψ d)
  filter_upwards [h_char, h_twist, eventually_ge_atTop (8 * N + 2)]
    with l hl_char hl_twist hl s h_re h_norm
  have hl_two : 2 ≤ l := by linarith [show 0 ≤ N from Nat.cast_nonneg _]
  have hl_one : 1 ≤ l := one_le_two.trans hl_two
  have h_re' : 1 - 1 / l ^ 25 ≤ s.re := by
    linarith [one_div_pow_le_one_div_pow_of_le hl_one (show 25 ≤ 26 by norm_num)]
  have h_half : 1 / 2 ≤ s.re := by
    have h_pow : 2 ≤ l ^ 25 := hl_two.trans (le_self_pow₀ hl_one (by simp))
    linarith [one_div_le_one_div_of_le two_pos h_pow]
  obtain ⟨h_char_ne, h_char_le⟩ := forall_and.1 fun ψ ↦ hl_char ψ s h_re' h_norm
  obtain ⟨h_twist_ne, h_twist_le⟩ := forall_and.1 fun ψ ↦ hl_twist ψ s h_re' h_norm
  constructor
  · exact (analyticAt_logDerivMean h_char_ne h_twist_ne).differentiableAt.fun_div
      differentiableAt_id (ne_zero_of_re_pos (by linarith))
  · calc ‖logDerivMean d q s / s‖ ≤ (N * (2 * (2 * l ^ 25)) + 1) / (1 / 2) := by
          grw [norm_div, norm_logDerivMean_le h_char_le h_twist_le, ← re_le_norm s, ← h_half]
      _ ≤ (8 * N + 2) * l ^ 25 := by linarith [one_le_pow₀ hl_one (n := 25)]
      _ ≤ l ^ 26 := by grw [hl, pow_succ' l 25]

private lemma primeRemainder_transform (hd : d ≠ 2) (h_cop : q.Coprime d) (s : ℂ) (hs : 2 < s.re) :
    (logDerivMean d q s / s - logDerivMean d q 1 / 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
  simp [integral_primeRemainder hd h_cop hs, ofReal_re_logDerivMean_one hd h_cop]

/-- The centered remainder has stretched-exponential decay at the far cutoff. -/
theorem eventually_abs_primeRemainder_le_exp (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ∀ᶠ x : ℝ in atTop, |primeRemainder d q x| ≤
      53 * rexp (-(x.log ^ (1 / 27 : ℝ) / 3)) := by
  have h := eventually_abs_le_exp_of_transform (by fun_prop [primeRemainder, lambdaKSum])
    (fun u v ↦ abs_primeRemainder_exp_sub_le) (F := fun s ↦ logDerivMean d q s / s)
    (primeRemainder_transform hd h_cop) (by decide : 4 ≤ 26)
    eventually_norm_logDerivMean_div_le
  have step : ∀ᶠ u : ℝ in atTop, |primeRemainder d q (rexp u)| ≤
      (1 + 2 * 26 : ℝ) * rexp (-(u ^ (1 / 27 : ℝ) / 3)) := by
    apply eventually_atTop_of_four_mul_pow 27 (by decide)
    filter_upwards [h, eventually_ge_atTop 0] with v hv hv₀
    simpa only [show (1 / 27 : ℝ) = ((27 : ℕ)⁻¹ : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast (show 0 ≤ 4 * v by positivity) (by decide : (27 : ℕ) ≠ 0)] using hv
  filter_upwards [Real.tendsto_log_atTop.eventually step, eventually_gt_atTop 0] with x hx hx₀
  norm_num [Real.exp_log hx₀] at hx ⊢
  exact hx

/-- **Prime number theorem** in the class `1` mod `q`, with weights `λ(n) = Λ(n) (1 - (n/d))`. Let
`d` be an odd prime and `q` prime to `d`. For every natural number `B` the remainder
`primeRemainder d q`, that is `R_q(y) = ∑_{n ≤ y, n ≡ 1} λ(n) (1/n - 1/y) - log y / φ(q) - c_q`,
satisfies `|R_q(y)| ≤ (log y) ^ (-B)` for all large `y`, by a Tauberian theorem applied to the
Laplace transform of `v ↦ R_q(e ^ v)`; it also follows from the Siegel–Walfisz theorem. -/
theorem eventually_abs_primeRemainder_le (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ 1 / y.log ^ B := by
  -- Apply the Tauberian theorem to `v ↦ R_q(e^v)` and `F(s) = logDerivMean d q s / s`.
  have h_bound : ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B :=
    eventually_abs_le_inv_pow_of_transform (by fun_prop [primeRemainder, lambdaKSum])
      (fun u v ↦ abs_primeRemainder_exp_sub_le) (F := fun s ↦ logDerivMean d q s / s)
      (primeRemainder_transform hd h_cop) eventually_norm_logDerivMean_div_le B
  filter_upwards [tendsto_log_atTop.eventually h_bound, eventually_gt_atTop 0] with y hy hy_pos
  rwa [Real.exp_log hy_pos] at hy

/-- For an odd prime `d` and `q` prime to `d` the remainder `primeRemainder d q` tends to `0` at
infinity. Thus the constant `c_q = re (logDerivMean d q 1)` subtracted in it is the limit of
`∑_{n ≤ y, n ≡ 1 mod q} Λ(n) (1 - (n/d)) (1/n - 1/y) - log y / φ(q)`. -/
theorem tendsto_primeRemainder (hd : d ≠ 2) (h_cop : q.Coprime d) :
    Tendsto (primeRemainder d q) atTop (𝓝 0) := by
  have h_le : ∀ᶠ y : ℝ in atTop, ‖primeRemainder d q y‖ ≤ 1 / y.log := by
    simpa only [pow_one, Real.norm_eq_abs] using eventually_abs_primeRemainder_le hd h_cop 1
  exact squeeze_zero_norm' h_le (tendsto_log_atTop.const_div_atTop 1)

end New
