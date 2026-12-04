import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RegularizedZetaPartialLimit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorApproximation

/-!
# Bounds for the actual regularized principal function

The corrected zeta partial sum gives a quantitative approximation at
every positive modulus. The same estimate pays for the original disk
magnitude, the center test and a Cauchy derivative cap on the rectangle.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalApproximantBounds

open Complex DirichletCharacter Metric Set
open OneSidedPrincipalEulerFactors (principalEulerFactor regularized_principal_euler_factors)
open PrincipalRegularizedFactors (norm_principal_at_two norm_principal_factor_product_le
  norm_regularized_principal_le)
open RegularizedZetaPartialSums (partialSum partialSum_error_le)
open QuarticTaylorApproximation (anchor outerRadius magnitude)
open scoped BigOperators

/-- A concrete entire approximant at an arbitrary principal modulus. -/
noncomputable def principalPartial (q N : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, principalEulerFactor p z)*partialSum N z

theorem differentiable_principalPartial (q N : ℕ) : Differentiable ℂ (principalPartial q N) := by
  unfold principalPartial
  apply Differentiable.mul _ (RegularizedZetaPartialSums.differentiable_partial N)
  apply Differentiable.fun_finsetProd
  intro p hp
  unfold principalEulerFactor
  exact (differentiable_const _).sub
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero)))

theorem principalPartial_error_le (q : ℕ) [NeZero q] (N : ℕ) (hN : 0 < N)
    {z : ℂ} (hz : 0 < z.re) :
    ‖principalPartial q N z-LFunctionTrivChar₁ q z‖ ≤
      (q : ℝ)*(‖z-1‖*‖z‖*((N : ℝ)^(-z.re)/z.re)) := by
  rw [principalPartial,regularized_principal_euler_factors q z,← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul (norm_principal_factor_product_le q hz) (partialSum_error_le N hN hz)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem norm_principal_positive_half_plane (q : ℕ) [NeZero q] {δ B : ℝ}
    (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) (hzB : ‖z‖ ≤ B) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (q : ℝ)*(B+3+(B+1)*B/δ) := by
  have hz₀ : 0 < z.re := hδ.trans_le hz
  have hB : 0 ≤ B := (norm_nonneg _).trans hzB
  have hsub : ‖z-1‖ ≤ B+1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have ht := partialSum_error_le 1 (by decide) hz₀
  simp only [Nat.cast_one,Real.one_rpow] at ht
  have hp : partialSum 1 z = (z-1)+((2 : ℝ) : ℂ)^(1-z) := by
    norm_num [partialSum]
  have hpow : ‖((2 : ℝ) : ℂ)^(1-z)‖ ≤ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),sub_re,one_re]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 1-z.re ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hp' : ‖partialSum 1 z‖ ≤ B+3 := by
    rw [hp]
    exact (norm_add_le _ _).trans (by linarith)
  have ht' : ‖LFunctionTrivChar₁ 1 z-partialSum 1 z‖ ≤ (B+1)*B/δ := by
    refine ht.trans ?_
    rw [mul_one_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul hsub hzB (norm_nonneg _) (by positivity)) hz₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ hz)
  refine (norm_regularized_principal_le q hz₀).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith only [norm_le_norm_sub_add (LFunctionTrivChar₁ 1 z) (partialSum 1 z),hp',ht']

/-- The unchanged outer Taylor circle pays for the actual principal factor. -/
theorem norm_principal_outer_disk (q : ℕ) [NeZero q] (J : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (magnitude q J : ℝ) := by
  let a : ℝ := anchor J
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hdist : ‖z-(a : ℂ)‖ ≤ a-1/128 := by
    simpa only [outerRadius,mem_closedBall,dist_eq_norm,a,Complex.ofReal_natCast] using hz
  have hre := (Complex.abs_re_le_norm (z-(a : ℂ))).trans hdist
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hzre : 1/128 ≤ z.re := by linarith only [(abs_le.1 hre).1]
  have hzn : ‖z‖ ≤ 2*a := by
    refine (norm_le_norm_sub_add z (a : ℂ)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith only [hdist]
  have h := norm_principal_positive_half_plane q (by norm_num : (0 : ℝ) < 1/128) hzre hzn
  have hscalar : 2*a+3+(2*a+1)*(2*a)/(1/128) ≤ 2048*(a+1)^2 := by
    norm_num
    nlinarith only [ha,sq_nonneg a]
  unfold magnitude
  push_cast
  calc
    _ ≤ (q : ℝ)*(2*a+3+(2*a+1)*(2*a)/(1/128)) := h
    _ ≤ (q : ℝ)*(2048*(a+1)^2) := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ)+1)*(2048*(a+1)^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold a; ring

/-- The two report inputs on the original left disks, for any polynomial
with the stated value error against the actual principal function. -/
theorem principal_approximant_disk_inputs (q : ℕ) [NeZero q] (j : ℕ)
    (P : Polynomial ℂ) (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2)
    (hApprox : ∀ z ∈ closedBall c (63/32), ‖P.eval z-LFunctionTrivChar₁ q z‖ ≤ 1/8) :
    (∀ z ∈ sphere c (63/32), ‖P.eval z‖ ≤ 200*(q : ℝ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖P.eval c‖ := by
  constructor
  · intro z hz
    let B : ℝ := (j : ℝ)+8
    have hd : ‖z-c‖ = 63/32 := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re,hc,hd] at hre
    have hzre : 1/32 ≤ z.re := by linarith only [(abs_le.1 hre).1]
    have hcn : ‖c‖ ≤ (j : ℝ)+5/2 := by
      have hb := Complex.norm_le_abs_re_add_abs_im c
      rw [hc,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hb
      linarith
    have hzn : ‖z‖ ≤ B := by
      have hb := norm_le_norm_sub_add z c
      rw [hd] at hb
      dsimp only [B]
      linarith
    have hF := norm_principal_positive_half_plane q (by norm_num : (0 : ℝ) < 1/32) hzre hzn
    have herr := hApprox z (mem_closedBall.2 (mem_sphere.1 hz).le)
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
    have hB : (8 : ℝ) ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcoef : B+3+(B+1)*B/(1/32)+1/8 ≤ 200*B^2 := by
      norm_num
      nlinarith only [hB,sq_nonneg B]
    have hscaled := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) q)
    have hqpay : (1/8 : ℝ) ≤ (q : ℝ)*(1/8) := by linarith
    change ‖P.eval z‖ ≤ 200*(q : ℝ)*B^2
    nlinarith only [hF,herr,norm_le_norm_sub_add (P.eval z) (LFunctionTrivChar₁ q z),hscaled,hqpay]
  · have hF := norm_principal_at_two q hc
    have herr := hApprox c (mem_closedBall_self (by norm_num))
    have h := norm_sub_norm_le (LFunctionTrivChar₁ q c) (P.eval c)
    rw [norm_sub_rev] at h
    linarith

/-- A common explicit Cauchy derivative cap on the original rectangle. -/
def derivativeCap (q J : ℕ) : ℕ := 2^18*q*(J+14)^2

theorem norm_principal_derivative_le (q J : ℕ) [NeZero q] {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖deriv (LFunctionTrivChar₁ q) z‖ ≤ (derivativeCap q J : ℝ) := by
  let F := LFunctionTrivChar₁ q
  let B : ℝ := (J : ℝ)+14
  have hb : ∀ w ∈ sphere z (1/256), ‖F w‖ ≤ (q : ℝ)*(B+3+(B+1)*B/(1/128)) := by
    intro w hw
    have hdist : ‖w-z‖ = 1/256 := by simpa only [mem_sphere,dist_eq_norm] using hw
    have hre := (Complex.abs_re_le_norm (w-z)).trans_eq hdist
    rw [Complex.sub_re] at hre
    have hwre : 1/128 ≤ w.re := by linarith only [hleft,(abs_le.1 hre).1]
    have hzn : ‖z‖ ≤ (J : ℝ)+12 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg (by linarith only [hleft])]
      linarith only [hheight,hright]
    have hwn : ‖w‖ ≤ B := by
      refine (norm_le_norm_sub_add w z).trans ?_
      rw [hdist]
      dsimp only [B]
      linarith only [hzn]
    exact norm_principal_positive_half_plane q (by norm_num) hwre hwn
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1/256) (differentiable_LFunctionTrivChar₁ q).diffContOnCl hb
  have hB : (14 : ℝ) ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hscalar : 256*(B+3+(B+1)*B/(1/128)) ≤ (2 : ℝ)^18*B^2 := by
    norm_num
    nlinarith only [hB,sq_nonneg B]
  have hpay := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg (α := ℝ) q)
  refine hc.trans ?_
  unfold derivativeCap
  push_cast
  change _ ≤ (262144 : ℝ)*(q : ℝ)*B^2
  norm_num at hpay ⊢
  nlinarith only [hpay]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalApproximantBounds
