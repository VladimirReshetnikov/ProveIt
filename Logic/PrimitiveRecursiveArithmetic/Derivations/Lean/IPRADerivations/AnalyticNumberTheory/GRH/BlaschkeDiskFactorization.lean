import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CanonicalDecomposition

/-!
# Bounded holomorphic remainders after removing disk zeros

Removing a zero by its Blaschke factor leaves the boundary modulus unchanged.
Here the zeros in the smaller closed disk are removed with their multiplicity
and the resulting remainder is bounded on the entire larger disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlaschkeDiskFactorization

open Complex Filter Metric Set MeromorphicOn
open scoped BigOperators ComplexConjugate

/-- The Blaschke factor with a zero at `a` in the disk of radius `R`. -/
noncomputable def factor (R : ℝ) (a z : ℂ) : ℂ :=
  (R : ℂ) * (z - a) / ((R : ℂ) ^ 2 - conj a * z)

private theorem norm_conj_mul_lt {R : ℝ} {a z : ℂ}
    (ha : a ∈ ball 0 R) (hz : z ∈ closedBall 0 R) :
    ‖conj a * z‖ < R ^ 2 := by
  have ha' := mem_ball_zero_iff.1 ha
  have hz' := mem_closedBall_zero_iff.1 hz
  rw [norm_mul, norm_conj, pow_two]
  exact (mul_le_mul_of_nonneg_left hz' (norm_nonneg a)).trans_lt
    (mul_lt_mul_of_pos_right ha' ((norm_nonneg a).trans_lt ha'))

private theorem denominator_ne_zero {R : ℝ} {a z : ℂ}
    (ha : a ∈ ball 0 R) (hz : z ∈ closedBall 0 R) :
    (R : ℂ) ^ 2 - conj a * z ≠ 0 := by
  have h := norm_conj_mul_lt ha hz
  have hR := (norm_nonneg a).trans_lt (mem_ball_zero_iff.1 ha)
  rw [sub_ne_zero]
  intro e
  have he := congrArg norm e
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at he
  exact h.ne he.symm

/-- On the boundary of its disk the factor has modulus one. -/
theorem norm_factor_on_sphere {R : ℝ} {a z : ℂ}
    (ha : a ∈ ball 0 R) (hz : z ∈ sphere 0 R) : ‖factor R a z‖ = 1 := by
  have he : factor R a z = (canonicalFactor R a z)⁻¹ := by
    rw [factor, canonicalFactor_apply, inv_div]
  rw [he, norm_inv, norm_canonicalFactor_eval_circle_eq_one ha hz, inv_one]

/-- A Blaschke factor at the center of its disk has norm at most one. -/
theorem norm_factor_at_zero_le_one {R : ℝ} {a : ℂ} (hR : 0 < R)
    (ha : ‖a‖ ≤ R) : ‖factor R a 0‖ ≤ 1 := by
  rw [factor, mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  apply (div_le_iff₀ (pow_pos hR _)).2
  rw [one_mul, pow_two]
  exact mul_le_mul_of_nonneg_left ha hR.le

/-- The normalization loses at most a factor of twice the disk radius
in a lower bound based on distance from the corresponding zero. -/
theorem distance_div_le_norm_factor {R : ℝ} {a z : ℂ}
    (ha : a ∈ ball 0 R) (hz : z ∈ closedBall 0 R) :
    ‖z - a‖ / (2 * R) ≤ ‖factor R a z‖ := by
  have hR := (norm_nonneg a).trans_lt (mem_ball_zero_iff.1 ha)
  have hD : ‖(R : ℂ) ^ 2 - conj a * z‖ ≤ 2 * R ^ 2 := by
    calc
      _ ≤ ‖(R : ℂ) ^ 2‖ + ‖conj a * z‖ := norm_sub_le _ _
      _ ≤ R ^ 2 + R ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        exact add_le_add le_rfl (norm_conj_mul_lt ha hz).le
      _ = _ := by ring
  rw [factor, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  apply (le_div_iff₀ (norm_pos_iff.2 (denominator_ne_zero ha hz))).2
  calc
    _ ≤ (‖z - a‖ / (2 * R)) * (2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hD (div_nonneg (norm_nonneg _) (by positivity))
    _ = R * ‖z - a‖ := by field_simp

/-- The finite set of zeros indexed by the divisor on a closed disk. -/
noncomputable def roots (F : ℂ → ℂ) (r : ℝ) : Finset ℂ :=
  ((divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).toFinset

/-- The multiplicity read from the divisor on the closed disk. -/
noncomputable def multiplicity (F : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
  (divisor F (closedBall 0 r) a).toNat

theorem mem_roots_iff {F : ℂ → ℂ} {r : ℝ} {a : ℂ} :
    a ∈ roots F r ↔ divisor F (closedBall 0 r) a ≠ 0 := by
  simp [roots, Function.mem_support]

theorem mem_closedBall_of_mem_roots {F : ℂ → ℂ} {r : ℝ} {a : ℂ}
    (ha : a ∈ roots F r) : a ∈ closedBall 0 r :=
  (divisor F (closedBall 0 r)).supportWithinDomain (mem_roots_iff.1 ha)

private theorem divisor_eq_of_mem_closedBall {F : ℂ → ℂ} {r R : ℝ} {a : ℂ}
    (hr : r ≤ R) (hF : AnalyticOnNhd ℂ F (closedBall 0 R))
    (ha : a ∈ closedBall 0 r) :
    divisor F (closedBall 0 R) a = divisor F (closedBall 0 r) a := by
  have hsub : closedBall (0 : ℂ) r ⊆ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall hr
  rw [hF.divisor_apply (hsub ha), (hF.mono hsub).divisor_apply ha]

private theorem extract_linear_factors {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R)) (hF₀ : F 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, G z ≠ 0) ∧
      ∀ z ∈ closedBall 0 R,
        F z = (∏ a ∈ roots F R, (z - a) ^ multiplicity F R a) * G z := by
  classical
  have h₀ : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have hOrd : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt F u ≠ ⊤ := by
    apply (hF.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      (Metric.isConnected_closedBall hR.le)).1
    use ⟨0, h₀⟩
    rw [(hF 0 h₀).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hF₀]
    exact WithTop.coe_ne_top
  obtain ⟨G, hG, hG₀, he⟩ := hF.meromorphicOn.extract_zeros_poles hOrd
    ((divisor F (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R))
  let P (z : ℂ) := ∏ a ∈ roots F R, (z - a) ^ multiplicity F R a
  have hPz : ∀ z : ℂ, AnalyticAt ℂ P z := by
    intro z
    apply Finset.analyticAt_fun_prod
    intro a _
    fun_prop
  have hp : (∏ᶠ a, (· - a) ^ divisor F (closedBall 0 R) a) = P := by
    rw [finprod_eq_finsetProd_of_mulSupport_subset]
    · funext z
      simp only [P, Finset.prod_apply, Pi.pow_apply, multiplicity]
      apply Finset.prod_congr rfl
      intro a _
      have h := hF.divisor_nonneg a
      rw [← zpow_natCast, Int.toNat_of_nonneg h]
    · intro a ha
      exact mem_roots_iff.2 (fun hz => ha (by simp [hz]))
  rw [hp] at he
  refine ⟨G, hG, fun z hz => hG₀ ⟨z, hz⟩, fun z hz => ?_⟩
  have hPG := (hPz z).mul (hG z hz)
  have hperf : Preperfect (closedBall (0 : ℂ) R) := by
    rw [← closure_ball 0 hR.ne']
    exact isOpen_ball.perfect_closure.2
  have he' := (hF z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
    hPG.meromorphicAt hz hperf (by simpa only [Pi.smul_apply', smul_eq_mul] using he)
  exact ((hF z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hPG.continuousAt).1 he'
    |>.eq_of_nhds

/-- Divide out every zero in the smaller closed disk using the larger disk's
Blaschke factors. The quotient is holomorphic and obeys the same bound as
`F` on the larger disk, and it is nonzero throughout the smaller disk. -/
theorem exists_bounded_zero_free_remainder {F : ℂ → ℂ} {r R M : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) (hF : AnalyticOnNhd ℂ F (closedBall 0 R)) (hF₀ : F 0 ≠ 0)
    (hM : ∀ z ∈ sphere 0 R, ‖F z‖ ≤ M) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ‖G z‖ ≤ M) ∧
      (∀ z ∈ closedBall 0 r, G z ≠ 0) ∧
      ∀ z ∈ closedBall 0 R,
        F z = (∏ a ∈ roots F r, factor R a z ^ multiplicity F r a) * G z := by
  classical
  have hR := hr.trans_lt hrR
  have hrSub : roots F r ⊆ roots F R := by
    intro a ha
    exact mem_roots_iff.2 (divisor_eq_of_mem_closedBall hrR.le hF
      (mem_closedBall_of_mem_roots ha) ▸ (mem_roots_iff.1 ha))
  have haBall {a : ℂ} (ha : a ∈ roots F r) : a ∈ ball 0 R :=
    (closedBall_subset_ball hrR) (mem_closedBall_of_mem_roots ha)
  obtain ⟨G₀, hG₀, hG₀nz, hFsplit⟩ := extract_linear_factors hR hF hF₀
  let S := roots F R \ roots F r
  let correction (a z : ℂ) := ((R : ℂ) ^ 2 - conj a * z) / (R : ℂ)
  let P (z : ℂ) := ∏ a ∈ S, (z - a) ^ multiplicity F R a
  let C (z : ℂ) := ∏ a ∈ roots F r, correction a z ^ multiplicity F r a
  let G (z : ℂ) := P z * C z * G₀ z
  have hRnz : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hG : AnalyticOnNhd ℂ G (closedBall 0 R) := by
    intro z hz
    refine (AnalyticAt.mul ?_ ?_).mul (hG₀ z hz)
    · apply Finset.analyticAt_fun_prod
      intro a _
      fun_prop
    · apply Finset.analyticAt_fun_prod
      intro a _
      unfold correction
      fun_prop
  have he : ∀ z ∈ closedBall 0 R,
      F z = (∏ a ∈ roots F r, factor R a z ^ multiplicity F r a) * G z := by
    intro z hz
    rw [hFsplit z hz, ← Finset.prod_sdiff hrSub]
    have hInner : (∏ a ∈ roots F r, (z - a) ^ multiplicity F R a) =
        (∏ a ∈ roots F r, factor R a z ^ multiplicity F r a) * C z := by
      unfold C
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a ha
      rw [← mul_pow, multiplicity, divisor_eq_of_mem_closedBall hrR.le hF
        (mem_closedBall_of_mem_roots ha)]
      change (z - a) ^ multiplicity F r a =
        (factor R a z * correction a z) ^ multiplicity F r a
      congr 1
      unfold factor correction
      have hD := denominator_ne_zero (haBall ha) hz
      calc
        z - a = (z - a) * 1 := by rw [mul_one]
        _ = (z - a) * (((R : ℂ) / ((R : ℂ) ^ 2 - conj a * z)) *
            (((R : ℂ) ^ 2 - conj a * z) / (R : ℂ))) := by
          rw [div_mul_div_comm, mul_comm (R : ℂ), div_self (mul_ne_zero hD hRnz)]
        _ = _ := by
          simp only [div_eq_mul_inv]
          ac_rfl
    rw [hInner]
    change P z * (_ * C z) * G₀ z = _ * (P z * C z * G₀ z)
    ac_rfl
  refine ⟨G, hG, ?_, ?_, he⟩
  · intro z hz
    rw [← closure_ball 0 hR.ne'] at hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hG.differentiableOn.diffContOnCl_ball subset_rfl) _ hz
    intro w hw
    have hw' := frontier_ball_subset_sphere hw
    have hb : ‖∏ a ∈ roots F r, factor R a w ^ multiplicity F r a‖ = 1 := by
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro a ha
      rw [norm_pow, norm_factor_on_sphere (haBall ha) hw', one_pow]
    have hFw := hM w hw'
    rw [he w (sphere_subset_closedBall hw'), norm_mul, hb, one_mul] at hFw
    exact hFw
  · intro z hz
    have hzR : z ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall hrR.le hz
    have hPnz : P z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.2
      intro a ha
      have hmem := Finset.mem_sdiff.1 ha
      refine pow_ne_zero _ (sub_ne_zero.2 ?_)
      intro e
      subst a
      exact hmem.2 (mem_roots_iff.2 (divisor_eq_of_mem_closedBall hrR.le hF hz ▸
        (mem_roots_iff.1 hmem.1)))
    have hCnz : C z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.2
      intro a ha
      exact pow_ne_zero _ (div_ne_zero (denominator_ne_zero (haBall ha) hzR) hRnz)
    exact mul_ne_zero (mul_ne_zero hPnz hCnz) (hG₀nz z hzR)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlaschkeDiskFactorization
