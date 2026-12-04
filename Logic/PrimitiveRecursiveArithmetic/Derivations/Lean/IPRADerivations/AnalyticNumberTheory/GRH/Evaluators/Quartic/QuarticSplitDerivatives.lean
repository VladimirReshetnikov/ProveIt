import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplit
import Mathlib.Analysis.Complex.Liouville

/-!
# Value and derivative errors for the same split quartic polynomial

Cauchy's derivative bound on a disk of radius 1/256 converts value
precision on the inner Taylor disk into derivative precision on the exact
rectangle. The original Taylor anchor and radii suffice.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitDerivatives

open QuarticTaylorApproximation QuarticTaylorSplit GaussianTaylorGrid
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open OneSidedSplitPolynomial Metric Polynomial

/-- A bound on the full Taylor disk also pays for the first derivative
on the actual rectangle with a factor of 256. -/
theorem derivative_error_of_entire_disk_approximation (J : ℕ) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (P : Polynomial ℂ) {ε : ℝ}
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-L z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖P.derivative.eval z-deriv L z‖ ≤ 256*ε := by
  let f := fun w => P.eval w-L w
  have hf : Differentiable ℂ f := P.differentiable.sub hL
  have hderiv : deriv f z = P.derivative.eval z-deriv L z := by
    exact ((P.hasDerivAt z).sub (hL z).hasDerivAt).deriv
  have hlocal : ∀ w ∈ sphere z (1/256), ‖f w‖ ≤ ε := by
    intro w hw
    apply happrox
    have hw' : ‖w-z‖ = 1/256 := by simpa only [mem_sphere,dist_eq_norm] using hw
    refine (norm_sub_le_norm_sub_add_norm_sub w z (anchor J : ℂ)).trans ?_
    rw [hw']
    have hz := mem_inner_disk_margin_of_rectangle J hleft hright hheight
    linarith only [hz]
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1/256) hf.diffContOnCl hlocal
  rw [hderiv] at hc
  exact hc.trans_eq (by ring)

/-- A bound on the full Taylor disk also pays for the first derivative
on the actual rectangle with a factor of 256. -/
theorem derivative_error_of_disk_approximation (m J : ℕ) (hm : Nat.Prime (4*m+1))
    (P : Polynomial ℂ) {ε : ℝ}
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-(character m hm).LFunction z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖P.derivative.eval z-deriv (character m hm).LFunction z‖ ≤ 256*ε :=
  derivative_error_of_entire_disk_approximation J
    (DirichletCharacter.differentiable_LFunction (character_ne_principal m hm))
    P happrox hleft hright hheight

/-- One rational split pays both errors at the requested precision. The
eight extra value bits pay the derivative on the contour rectangle. -/
theorem exists_split_value_and_derivative_approximation (m J k : ℕ)
    (hm : Nat.Prime (4*m+1)) :
    let q := 4*m+1
    let D := coefficientDenominator q J (k+8)
    let E := splitDenominator q J (k+8)
    let R := D*magnitude q J+3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ rootCountBound q J (k+8) ∧
      (∀ i, |u i| ≤ (E*R : ℕ) ∧ |v i| ≤ (E*R : ℕ)) ∧
      |u₀| ≤ (D*magnitude q J : ℕ) ∧ |v₀| ≤ (D*magnitude q J : ℕ) ∧
      let P := splitPolynomial Finset.univ (fun i => (anchor J : ℂ)+point E (u i) (v i))
        (point D u₀ v₀)
      (∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖P.eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^(k+8)) ∧
      ∀ z, 1/32 ≤ z.re → z.re ≤ 4 → |z.im| ≤ (J : ℝ)+8 →
        ‖P.derivative.eval z-deriv (character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  obtain ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,herr⟩ :=
    exists_split_approximation m J (k+8) hm (by omega)
  refine ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,herr,fun z hleft hright hheight => ?_⟩
  refine (derivative_error_of_disk_approximation m J hm _ herr hleft hright hheight).trans_eq ?_
  rw [pow_add]
  norm_num
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitDerivatives
