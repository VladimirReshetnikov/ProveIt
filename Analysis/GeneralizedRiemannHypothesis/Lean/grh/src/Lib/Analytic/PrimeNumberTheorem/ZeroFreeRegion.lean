import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth

/-!
# A zero-free disk at 1 for Dirichlet L-functions

For a Dirichlet character `χ` and large `l`, the function `L(s, χ)` has no zero with
`|s - 1| ≤ l⁻²⁵`, and its logarithmic derivative, with the pole removed, is at most `2 l²⁵` there.
If `χ²` is not principal, the inequality `|L(σ, 1)³ L(σ, χ)⁴ L(σ, χ²)| ≥ 1` at the one real point
`σ = 1 + 2 l⁻²⁵` bounds `L(σ, χ)` from below, and the bound for the derivative carries this over the
disk. If `χ²` is principal, the disk is treated by `𝖿_χ(1) ≠ 0` and continuity; so how large `l`
must be depends on `χ`.

Notions from other files:
* `entireL χ`: the entire function `L(s, χ)`, or `(s - 1) L(s, χ)` if `χ` is principal;
* `regularL χ`, written `𝖿_χ` in comments: `entireL χ`, divided by `s` if `χ` is principal.

## Relation to the literature

Known result: the classical zero-free region, here only near `1`, in the crude form with a power of
the logarithm that the 3-4-1 inequality gives directly. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, ch. 11.
-/

open Complex Real Filter Topology Metric
namespace New

variable {N : ℕ} [NeZero N]

/-- For all sufficiently small real `r`, the regularized L-function `regularL χ` (`L(s, χ)`, times
`(s - 1) / s` if `χ` is principal) has absolute value at least `r` within distance `r` of `1`. -/
lemma eventually_le_norm_regularL (χ : DirichletCharacter ℂ N) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : ℂ, ‖s - 1‖ ≤ r → r ≤ ‖regularL χ s‖ := by
  have h_pos : 0 < ‖regularL χ 1‖ := by simp [regularL, entireL_ne_zero χ (s := 1) le_rfl]
  have h_near : ∀ᶠ s : ℂ in 𝓝 1, ‖regularL χ 1‖ / 2 ≤ ‖regularL χ s‖ :=
    (differentiableAt_regularL χ one_pos).continuousAt.norm.eventually_const_le (half_lt_self h_pos)
  filter_upwards [eventually_le_nhds (half_pos h_pos), eventually_closedBall_subset h_near]
    with r hr h_ball s hs using hr.trans (h_ball (mem_closedBall_iff_norm.2 hs))

/-- Let `l ≥ 10¹⁰` and `N ≤ e^l`; if `χ²` is principal, let `|𝖿_χ| ≥ 1 / l` within `1 / l` of `1`,
where `𝖿_χ = regularL χ` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal.
Then `𝖿_χ(s) ≠ 0` and `|𝖿_χ'(s) / 𝖿_χ(s)| ≤ l²⁵` for `|s - 1| ≤ l⁻²⁵`. -/
lemma norm_logDeriv_regularL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (hs : ‖s - 1‖ ≤ 1 / l ^ 25) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 25 := by
  have hl_one : 1 ≤ l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have inv_pos : 0 < 1 / l := by positivity
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr; linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have hs_le : ‖s - 1‖ ≤ η := hs
  -- On the disk of radius `2 η` about `1` the derivative of `𝖿_χ` is at most `2 l³`.
  have bounds (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (2 * η)) : 1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - 1| ≤ ‖z - 1‖ := by simpa using abs_re_le_norm (z - 1)
    exact ⟨by linarith [(abs_le.1 h_dist).1],
      by linarith [norm_le_norm_sub_add z 1, norm_one (α := ℂ)]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (2 * η)) :
      ‖deriv (regularL χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (bounds z hz).1 (by linarith [(bounds z hz).2])
  have hs_mem : s ∈ closedBall (1 : ℂ) (2 * η) := mem_closedBall_iff_norm.2 (by linarith)
  have large_s : 6 / l ^ 22 ≤ ‖regularL χ s‖ := by
    by_cases hχ : χ ^ 2 = 1
    · calc 6 / l ^ 22 ≤ l / l ^ 2 := by gcongr <;> linarith
        _ = 1 / l := by field
        _ ≤ ‖regularL χ s‖ := h_near hχ s (by linarith)
    -- Otherwise use the 3-4-1 inequality at the real point `v = 1 + 2 η`: there
    -- `|𝖿_χ(v)| ≥ 12 / l²²`, and between `v` and `s` the function changes by at most
    -- `2 l³ · 3 η = 6 / l²²`.
    have hχ_ne : χ ≠ 1 := fun h ↦ hχ (by simp [h])
    let v : ℂ := 1 + (2 * η : ℝ)
    have re_v : v.re = 1 + 2 * η := by simp [v]
    have dist_v : ‖v - 1‖ = 2 * η := by simp [v, hη_pos.le]
    have hv_mem : v ∈ closedBall (1 : ℂ) (2 * η) := mem_closedBall_iff_norm.2 dist_v.le
    have product : 1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) v‖ ^ 3 * ‖LSeries (χ ·) v‖ ^ 4 *
        ‖LSeries ((χ ^ 2) ·) v‖ := by
      simpa only [ofReal_zero, mul_zero, add_zero, norm_mul, norm_pow, ge_iff_le] using
        χ.norm_LSeries_product_ge_one (show 0 < 2 * η by positivity) 0
    have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) v‖ ≤ 2 / η := calc
      _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη_pos) (by
        rw [re_v, one_div_one_div]
        linarith)
      _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη_pos (by linarith)]
      _ = 2 / η := by ring
    have char_le : ‖LSeries (χ ·) v‖ ≤ 2 * l * ‖regularL χ v‖ :=
      norm_LSeries_le_mul_norm_regularL χ (by linarith) hl_one fun h ↦ (hχ_ne h).elim
    have sq_char_le : ‖LSeries ((χ ^ 2) ·) v‖ ≤ 2 * l * l ^ 2 := by
      grw [norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by linarith) hl_one fun h ↦ (hχ h).elim,
        norm_regularL_le_sq (χ ^ 2) hl hN (by linarith [(bounds v hv_mem).1])
          (by linarith [(bounds v hv_mem).2])]
    have h_const : 256 * 12 ^ 4 ≤ l ^ 6 := by linarith [le_self_pow₀ hl_one (by norm_num : 6 ≠ 0)]
    have h_mul : 256 * l ^ 7 * (12 / l ^ 22) ^ 4 ≤ 256 * l ^ 7 * ‖regularL χ v‖ ^ 4 := calc
      _ = 256 * 12 ^ 4 / l ^ 81 := by field
      _ ≤ l ^ 6 / l ^ 81 := by gcongr
      _ = η ^ 3 := by simp only [η]; field
      _ ≤ η ^ 3 * ((2 / η) ^ 3 * (2 * l * ‖regularL χ v‖) ^ 4 * (2 * l * l ^ 2)) := by
        grw [← trivial_char_le, ← char_le, ← sq_char_le, ← product, mul_one]
      _ = 256 * l ^ 7 * ‖regularL χ v‖ ^ 4 := by field
    have large_v : 12 / l ^ 22 ≤ ‖regularL χ v‖ :=
      le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
        (le_of_mul_le_mul_left h_mul (by positivity))
    have dist_le : ‖v - s‖ ≤ 3 * η := by
      linarith [norm_sub_le_norm_sub_add_norm_sub v 1 s, norm_sub_rev (1 : ℂ) s]
    have change_le : ‖regularL χ v - regularL χ s‖ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall (1 : ℂ) (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        hv_mem
    have h_six : 2 * l ^ 3 * (3 * η) = 6 / l ^ 22 := by simp only [η]; field
    calc 6 / l ^ 22 = 12 / l ^ 22 - 2 * l ^ 3 * (3 * η) := by rw [h_six]; ring
      _ ≤ ‖regularL χ s‖ := by
        linarith [norm_sub_norm_le (regularL χ v) (regularL χ s),
          mul_le_mul_of_nonneg_left dist_le (show 0 ≤ 2 * l ^ 3 by positivity)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 2 * l ^ 3 / (6 / l ^ 22) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 25 / 3 := by field
    _ ≤ l ^ 25 := div_le_self (by positivity) (by norm_num)

/-- Let `χ` be a Dirichlet character mod `N ≥ 1`, `l ≥ 10¹⁰` and `N ≤ e^l`. If `χ²` is principal,
assume `|regularL χ z| ≥ 1 / l` whenever `|z - 1| ≤ 1 / l`, where `regularL χ` is `L(s, χ)` times
`(s - 1) / s` if `χ` is principal and `L(s, χ)` otherwise. Then for `|s - 1| ≤ l⁻²⁵` the entire
function `entireL χ` (equal to `L(s, χ)`, or to the continuation of `(s - 1) L(s, χ)` if `χ` is
principal) does not vanish at `s`, and its logarithmic derivative there has norm at most
`2 l²⁵`. -/
lemma norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (hs : ‖s - 1‖ ≤ 1 / l ^ 25) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have two_le : 2 ≤ l ^ 25 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 25 ≠ 0)]
  obtain ⟨h_ne, h_bound⟩ := norm_logDeriv_regularL_le χ hl hN h_near hs
  -- `regularL χ` is `entireL χ` divided by the factor `u`, which is `s` or `1`
  let u (z : ℂ) : ℂ := if χ = 1 then z else 1
  have h_eq : regularL χ = fun z : ℂ ↦ entireL χ z / u z := by
    ext z
    by_cases hχ : χ = 1 <;> simp [regularL, u, hχ]
  obtain ⟨h_entire, hu⟩ : entireL χ s ≠ 0 ∧ u s ≠ 0 := by rwa [h_eq, div_ne_zero_iff] at h_ne
  have u_diff : DifferentiableAt ℂ u s := by by_cases hχ : χ = 1 <;> simp [u, hχ]
  have h_split : logDeriv (entireL χ) s = logDeriv (regularL χ) s + logDeriv u s := by
    have h_div : logDeriv (fun z : ℂ ↦ entireL χ z / u z) s =
        logDeriv (entireL χ) s - logDeriv u s :=
      logDeriv_div s h_entire hu (analyticAt_entireL χ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs_norm : 1 / 2 ≤ ‖s‖ := by
      linarith [norm_sub_norm_le (1 : ℂ) s, norm_one (α := ℂ), norm_sub_rev (1 : ℂ) s,
        one_div_le_one_div_of_le two_pos two_le]
    by_cases hχ : χ = 1
    · simpa [u, hχ] using (one_div_le (by linarith) two_pos).2 hs_norm
    · simp [u, hχ]
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularL χ) s) (logDeriv u s)]

end New
