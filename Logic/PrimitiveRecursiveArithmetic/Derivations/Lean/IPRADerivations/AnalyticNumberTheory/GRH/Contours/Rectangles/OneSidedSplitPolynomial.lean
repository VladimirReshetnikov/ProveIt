import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Local root counts of the split approximant in the one-sided argument

Replace any chosen factors by affine polynomials with the same modulus
on the outer circle. The maximum modulus principle bounds the resulting
polynomial at the center. Indices, rather than distinct root values,
record multiplicity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSplitPolynomial

open Filter Metric Polynomial Set
open scoped BigOperators ComplexConjugate Topology

/-- The split approximant uses the supplied leading coefficient and indexed roots. -/
noncomputable def splitPolynomial {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading : ℂ) : Polynomial ℂ :=
  C leading * ∏ i ∈ s, (X - C (α i))

theorem eval_splitPolynomial {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading z : ℂ) :
    (splitPolynomial s α leading).eval z = leading * ∏ i ∈ s, (z - α i) := by
  simp [splitPolynomial,eval_prod]

/-- Each listed root contributes its actual pole to the logarithmic derivative. -/
theorem split_logDeriv {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading z : ℂ)
    (hlead : leading ≠ 0) (hz : ∀ i ∈ s, z ≠ α i) :
    logDeriv (fun w => (splitPolynomial s α leading).eval w) z =
      ∑ i ∈ s, (z-α i)⁻¹ := by
  simp_rw [eval_splitPolynomial]
  rw [logDeriv_const_mul _ _ hlead]
  rw [logDeriv_prod (fun i hi => sub_ne_zero.mpr (hz i hi)) (fun i _ => by fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  simp [logDeriv_apply,one_div]

/-- A selected affine factor with the same norm as the original factor on the circle. -/
noncomputable def reflected (c : ℂ) (R : ℝ) (a z : ℂ) : ℂ :=
  ((R : ℂ)^2 - conj (a-c)*(z-c))/(R : ℂ)

private theorem reflected_boundary (c a z : ℂ) {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere c R) : ‖reflected c R a z‖ = ‖z-a‖ := by
  have hr : ‖z-c‖ = R := by simpa [dist_eq_norm] using hz
  have hsq : (z-c)*conj (z-c) = (R : ℂ)^2 := by
    rw [Complex.mul_conj', hr]
  have eq : (R : ℂ)^2 - conj (a-c)*(z-c) = (z-c)*conj (z-a) := by
    rw [← hsq]
    simp only [map_sub]
    ring
  rw [reflected,eq,norm_div,norm_mul,Complex.norm_conj,hr,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_div_cancel_left₀ _ hR.ne']

private theorem reflected_center (c a : ℂ) {R : ℝ} (hR : 0 < R) :
    ‖reflected c R a c‖ = R := by
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp [reflected,pow_two,hr,Complex.norm_real,abs_of_pos hR]

/-- Replace the selected factors by their reflected affine polynomials. -/
noncomputable def reflectedProduct {ι : Type*} [DecidableEq ι] (s picked : Finset ι)
    (α : ι → ℂ) (leading c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  leading * (∏ i ∈ s \ picked, (z-α i)) * ∏ i ∈ picked, reflected c R (α i) z

theorem reflected_norm {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) (R : ℝ) (z : ℂ) :
    ‖reflectedProduct s picked α leading c R z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z-α i‖) * ∏ i ∈ picked, ‖reflected c R (α i) z‖ := by
  simp only [reflectedProduct,norm_mul,Complex.norm_prod]

private theorem split_norm_partition {ι : Type*} [DecidableEq ι] (s picked : Finset ι)
    (α : ι → ℂ) (leading z : ℂ) (hsubset : picked ⊆ s) :
    ‖(splitPolynomial s α leading).eval z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z-α i‖) * ∏ i ∈ picked, ‖z-α i‖ := by
  rw [eval_splitPolynomial,norm_mul,Complex.norm_prod,← Finset.prod_sdiff hsubset,mul_assoc]

/-- The reflected polynomial has the original maximum bound on the closed disk. -/
theorem reflected_bound {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) {R M : ℝ} (hR : 0 < R) (hsubset : picked ⊆ s)
    (hbound : ∀ z ∈ sphere c R, ‖(splitPolynomial s α leading).eval z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    ‖reflectedProduct s picked α leading c R z‖ ≤ M := by
  let Q := reflectedProduct s picked α leading c R
  have hQ (z : ℂ) (hz : z ∈ sphere c R) : ‖Q z‖ ≤ M := by
    simpa only [Q,reflected_norm,reflected_boundary c _ z hR hz,split_norm_partition s picked α leading z hsubset]
      using hbound z hz
  have hdiff : Differentiable ℂ Q := by
    have hi (i : ι) : Differentiable ℂ (fun z => reflected c R (α i) z) := by
      unfold reflected
      fun_prop
    have ho : Differentiable ℂ (fun z : ℂ => leading * ∏ i ∈ s \ picked, (z-α i)) := by
      fun_prop
    exact ho.mul (.fun_finsetProd fun i _ => hi i)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff.diffContOnCl
    (fun z hz => hQ z (frontier_ball_subset_sphere hz)) ?_
  rwa [closure_ball c hR.ne']

theorem reflected_center_ge {ι : Type*} [DecidableEq ι] (s picked : Finset ι) (α : ι → ℂ)
    (leading c : ℂ) {R : ℝ} (hR : 0 < R) (hsubset : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R) :
    ‖(splitPolynomial s α leading).eval c‖ ≤ ‖reflectedProduct s picked α leading c R c‖ := by
  rw [split_norm_partition s picked α leading c hsubset,reflected_norm]
  simp only [reflected_center c _ hR]
  apply mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hinside)
  positivity

/-- Translate the upper and lower bounds for the actual split polynomial to
a root count for any sublist of the indicated radius. -/
theorem root_count_bound {ι : Type*} (s picked : Finset ι) (α : ι → ℂ) (leading c : ℂ)
    {R r M L₀ : ℝ} (hR : 0 < R) (hr : 0 < r) (hL : 0 < L₀) (hsubset : picked ⊆ s)
    (hroot : ∀ i ∈ picked, ‖c - α i‖ ≤ r)
    (hbound : ∀ z ∈ sphere c R, ‖(splitPolynomial s α leading).eval z‖ ≤ M)
    (hcenter : L₀ ≤ ‖(splitPolynomial s α leading).eval c‖) :
    (picked.card : ℝ)*(1-r/R) ≤ Real.log (M/L₀) := by
  classical
  let Q := reflectedProduct s picked α leading c R
  have hnorm (z : ℂ) : ‖Q z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z - α i‖) * ∏ i ∈ picked, ‖reflected c R (α i) z‖ :=
    reflected_norm s picked α leading c R z
  have hp (z : ℂ) : ‖(splitPolynomial s α leading).eval z‖ =
      ‖leading‖ * (∏ i ∈ s \ picked, ‖z - α i‖) * ∏ i ∈ picked, ‖z - α i‖ :=
    split_norm_partition s picked α leading z hsubset
  have hQc : ‖Q c‖ ≤ M :=
    reflected_bound s picked α leading c hR hsubset hbound (mem_closedBall_self hR.le)
  let v := ‖leading‖ * ∏ i ∈ s \ picked, ‖c - α i‖
  have hv : 0 ≤ v := by positivity
  have hM : 0 < M := by
    have hpos : 0 < ‖(splitPolynomial s α leading).eval c‖ := hL.trans_le hcenter
    rw [hp] at hpos
    have hv' : 0 < v := pos_of_mul_pos_left hpos (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine (mul_pos hv' (pow_pos hR picked.card)).trans_le ?_
    simpa only [hnorm,reflected_center c _ hR,Finset.prod_const,v] using hQc
  have hsmall : L₀ ≤ M*(r/R)^picked.card := by
    have hrprod : (∏ i ∈ picked, ‖c-α i‖) ≤ r^picked.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hroot
    have hupper : v*R^picked.card ≤ M := by
      simpa only [hnorm,reflected_center c _ hR,Finset.prod_const,v] using hQc
    calc
      L₀ ≤ ‖(splitPolynomial s α leading).eval c‖ := hcenter
      _ ≤ v*r^picked.card := (hp c).le.trans (mul_le_mul_of_nonneg_left hrprod hv)
      _ = (v*R^picked.card)*(r/R)^picked.card := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hupper (by positivity)
  have hpR : 0 < r/R := div_pos hr hR
  have log_le := Real.log_le_log hL hsmall
  rw [Real.log_mul hM.ne' (pow_pos hpR _).ne', Real.log_pow] at log_le
  have hweight := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpR)
    (show 0 ≤ (picked.card : ℝ) by positivity)
  rw [Real.log_div hM.ne' hL.ne']
  linarith

/-- The two root caps in the local one-sided budget, with no degree factor.
The chosen indices for either cap can list roots with multiplicity. -/
theorem contour_root_caps {ι : Type*} (s outer inner : Finset ι) (α : ι → ℂ) (leading c : ℂ)
    (q j : ℕ) (houter : outer ⊆ s) (hinner : inner ⊆ s)
    (ho : ∀ i ∈ outer, ‖c - α i‖ ≤ 77/40)
    (hi : ∀ i ∈ inner, ‖c - α i‖ ≤ 117/64)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖) :
    (outer.card : ℝ) ≤ 45*Real.log (1600*(q : ℝ)*(j+8)^2) ∧
      (inner.card : ℝ) ≤ 14*Real.log (1600*(q : ℝ)*(j+8)^2) := by
  have hO := root_count_bound s outer α leading c (by norm_num : (0 : ℝ) < 63/32)
    (by norm_num : (0 : ℝ) < 77/40) (by norm_num : (0 : ℝ) < 1/8)
    houter ho hbound hcenter
  have hI := root_count_bound s inner α leading c (by norm_num : (0 : ℝ) < 63/32)
    (by norm_num : (0 : ℝ) < 117/64) (by norm_num : (0 : ℝ) < 1/8)
    hinner hi hbound hcenter
  have harg : (200*(q : ℝ)*((j : ℝ)+8)^2)/(1/8) = 1600*(q : ℝ)*(j+8)^2 := by ring
  rw [harg] at hO hI
  norm_num at hO hI
  constructor <;> linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSplitPolynomial
