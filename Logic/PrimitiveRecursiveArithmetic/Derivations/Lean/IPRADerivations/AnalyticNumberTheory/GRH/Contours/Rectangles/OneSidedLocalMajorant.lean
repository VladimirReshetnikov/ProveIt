import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPoleAverage

/-!
# The actual logarithmic derivative under the truncated left majorant

On a retained left line, horizontal root clearance implies the
clearance of every point of the line. The truncated pole terms then
equal the original absolute poles. The constant two pays for the
principal-character pole at one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLocalMajorant

open Metric Set
open scoped BigOperators
open OneSidedSplitPolynomial OneSidedRemainder OneSidedPoleAverage

/-- The source's integrand before multiplication by the smoothing kernel. -/
noncomputable def phi {ι : Type*} (s : Finset ι) (α : ι → ℂ) (leading δ z : ℂ) : ℂ :=
  -logDeriv (fun w => (splitPolynomial s α leading).eval w) z + δ/(z-1)

/-- The unit bin at the source center stays within the radius paid by the local derivative estimate. -/
theorem unit_bin_distance {c z : ℂ} (hc : c.re = 2)
    (hz₁ : 1/4 ≤ z.re) (hz₂ : z.re ≤ 2) (ht : |z.im-c.im| ≤ 1/2) :
    ‖z-c‖ ≤ 233/128 := by
  have hre : |z.re-c.re| ≤ 7/4 := by
    rw [hc,abs_of_nonpos (sub_nonpos.2 hz₂)]
    linarith
  have hre₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hre
  have him₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 ht
  simp only [sq_abs] at hre₂ him₂
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith

/-- The local bound for the actual split polynomial and regularizer
on a retained left side. The same truncated terms enter the checked
weighted mesh cost. -/
theorem phi_bounded_by_left_majorant {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 233/128) (hzLeft : z.re ≤ 3/8)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |z.re-(α i).re|) :
    ‖phi s α leading δ z‖ ≤ leftMajorant picked α (Real.log (1600*(q : ℝ)*(j+8)^2)) η z := by
  have hd (i : ι) (hi : i ∈ s) : η ≤ ‖z-α i‖ := by
    refine (hsep i hi).trans ?_
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z-α i)
  have hno (i : ι) (hi : i ∈ s) : z ≠ α i := sub_ne_zero.1 (norm_pos_iff.1 (hη.trans_le (hd i hi)))
  have hP := split_logDeriv_850 s picked α leading c q j hq hRlo hRhi hsub hinside houtside hbound hcenter hz hno
  have hone : (5/8 : ℝ) ≤ ‖z-1‖ := by
    have t := Complex.abs_re_le_norm (z-1)
    rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (by linarith)] at t
    linarith
  have hreg : ‖δ/(z-1)‖ ≤ 2 := by
    rw [norm_div]
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hsum :
      (∑ i ∈ picked, truncatedPole (α i) η z) = ∑ i ∈ picked, ‖z-α i‖⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [truncatedPole,max_eq_left (hd i (hsub hi))]
  have hPhi := norm_add_le (-logDeriv (fun w => (splitPolynomial s α leading).eval w) z) (δ/(z-1))
  rw [norm_neg] at hPhi
  unfold phi leftMajorant
  rw [hsum]
  linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLocalMajorant
