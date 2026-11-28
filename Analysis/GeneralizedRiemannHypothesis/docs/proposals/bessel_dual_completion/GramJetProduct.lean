import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.Linarith

/-! First-order bounds for differentiable products at a single point. -/
namespace GramJetProduct

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

noncomputable def jet (h : ℝ) (f : X → E) (x : X) : ℝ :=
  ‖f x‖ + h * ‖fderiv ℝ f x‖

/-- A contractive bilinear operation is contractive for the weighted first jet. -/
theorem jet_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hc : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖)
    {f : X → E} {g : X → F} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) {h : ℝ} (hh : 0 ≤ h) :
    jet h (fun z ↦ B (f z) (g z)) x ≤ jet h f x * jet h g x := by
  let A := fderiv ℝ f x
  let C := fderiv ℝ g x
  have hd : ‖fderiv ℝ (fun z ↦ B (f z) (g z)) x‖ ≤ ‖f x‖ * ‖C‖ + ‖A‖ * ‖g x‖ := by
    rw [B.fderiv_of_bilinear hf hg]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖B (f x) (C u) + B (A u) (g x)‖ ≤ _
    calc
      _ ≤ ‖B (f x) (C u)‖ + ‖B (A u) (g x)‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * (‖C‖ * ‖u‖) + (‖A‖ * ‖u‖) * ‖g x‖ :=
        add_le_add ((hc _ _).trans (mul_le_mul_of_nonneg_left (C.le_opNorm u) (norm_nonneg _)))
          ((hc _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg _)))
      _ = _ := by ring
  unfold jet
  change _ ≤ (‖f x‖ + h * ‖A‖) * (‖g x‖ + h * ‖C‖)
  exact (add_le_add (hc _ _) (mul_le_mul_of_nonneg_left hd hh)).trans (by
    nlinarith only [mul_nonneg (sq_nonneg h) (mul_nonneg (norm_nonneg A) (norm_nonneg C))])

/-- For operators linear over a normed scalar extension of the reals, such as
the complex field, the parameter is still differentiated over the reals.
Taking the operator spaces to be complex Euclidean spaces gives the rule for
products of rectangular complex matrices with their Euclidean operator norms. -/
theorem jet_composition {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    [NormedSpace K E] [NormedSpace K F] [NormedSpace K G]
    [IsScalarTower ℝ K E] [IsScalarTower ℝ K F] [IsScalarTower ℝ K G]
    {f : X → F →L[K] G} {g : X → E →L[K] F} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) {h : ℝ} (hh : 0 ≤ h) :
    jet h (fun z ↦ (f z).comp (g z)) x ≤ jet h f x * jet h g x :=
  jet_bilinear ((ContinuousLinearMap.compL K E F G).bilinearRestrictScalars ℝ)
    (fun u v ↦ u.opNorm_comp_le v) hf hg hh

end GramJetProduct
