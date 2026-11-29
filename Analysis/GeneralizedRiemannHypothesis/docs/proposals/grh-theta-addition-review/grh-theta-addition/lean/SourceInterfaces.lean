import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interface fixture for the two production proofs. It gives the local statements used by
the proofs, using paper hypotheses as class fields. It copies both replacement proof bodies
verbatim from the patch. It does not build the ProveIt modules. -/
noncomputable section
namespace SourceInterfaces
open Set

structure CMData where
  Λ : Set ℂ
  t : ℂ
  σ : ℂ → ℂ
  θ : ℂ → ℂ
  wp : ℂ → ℂ
  translatedY : ℂ → ℂ
  a₁ : ℂ

namespace CMData
def translatedX (C : CMData) (w : ℂ) : ℂ := C.wp (w + C.t) - C.wp C.t
end CMData

class AnalyticInput (C : CMData) where
  regular : IsOpen {w : ℂ | w + C.t ∉ C.Λ}
  halfPeriod : C.t ∉ C.Λ
  sigmaDiff : Differentiable ℂ C.σ
  thetaDiff : Differentiable ℂ C.θ
  sigmaDerivDiff : DifferentiableAt ℂ (deriv C.σ) 0
  thetaDerivDiff : DifferentiableAt ℂ (deriv C.θ) 0
  wpDiff : ∀ w, w ∉ C.Λ → DifferentiableAt ℂ C.wp w
  yDiff : DifferentiableAt ℂ C.translatedY 0
  coordinateDifferential : ∀ w, deriv C.translatedX w = 2*C.translatedY w + C.a₁*C.translatedX w
  yZero : C.translatedY 0 = 0
  dyZero : deriv C.translatedY 0 = 1
  sigmaZero : C.σ 0 = 0
  dsZero : deriv C.σ 0 = 1
  thetaZero : C.θ 0 = 1
  thetaEven : ∀ w, C.θ (-w) = C.θ w
  thetaAddition : ∀ {z}, z + C.t ∉ C.Λ → ∀ w, C.θ (z+w) * C.θ (z-w) =
    C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2)
  sigmaAddition : ∀ {z w}, z ∉ C.Λ → w ∉ C.Λ → C.σ (z+w)*C.σ (z-w) =
    (C.wp w - C.wp z) * (C.σ z ^ 2 * C.σ w ^ 2)
  thetaSquare : ∀ {z}, z ∉ C.Λ → C.θ z ^ 2 = (C.wp z - C.wp C.t) * C.σ z ^ 2
  extend : ∀ {f g : ℂ → ℂ} (u : ℂ), Differentiable ℂ f → Differentiable ℂ g →
    (∀ w, w+u ∉ C.Λ → f w = g w) → ∀ w, f w = g w

namespace CMData
variable (C : CMData) [AnalyticInput C]
lemma isOpen_setOf_add_t_notMem : IsOpen {w : ℂ | w + C.t ∉ C.Λ} := AnalyticInput.regular (C := C)
lemma t_notMem : C.t ∉ C.Λ := AnalyticInput.halfPeriod (C := C)
lemma theta_neg : ∀ w : ℂ, C.θ (-w) = C.θ w := AnalyticInput.thetaEven (C := C)
lemma theta_add_mul_theta_sub {z : ℂ} : z + C.t ∉ C.Λ → ∀ w, C.θ (z+w) * C.θ (z-w) = C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2) := AnalyticInput.thetaAddition (C := C) (z := z)
lemma theta_sq {z : ℂ} : z ∉ C.Λ → C.θ z ^ 2 = (C.wp z-C.wp C.t)*C.σ z ^ 2 := AnalyticInput.thetaSquare (C := C) (z := z)
@[simp] lemma deriv_translatedX : ∀ w, deriv C.translatedX w = 2*C.translatedY w + C.a₁*C.translatedX w := AnalyticInput.coordinateDifferential (C := C)
lemma eq_of_eq_off_lattice {f g : ℂ → ℂ} : ∀ (u : ℂ), Differentiable ℂ f → Differentiable ℂ g → (∀ w, w + u ∉ C.Λ → f w = g w) → ∀ w, f w = g w := AnalyticInput.extend (C := C) (f := f) (g := g)

attribute [simp] AnalyticInput.yZero AnalyticInput.dyZero AnalyticInput.sigmaZero AnalyticInput.dsZero AnalyticInput.thetaZero
attribute [fun_prop] AnalyticInput.sigmaDiff AnalyticInput.thetaDiff AnalyticInput.sigmaDerivDiff AnalyticInput.thetaDerivDiff AnalyticInput.wpDiff AnalyticInput.yDiff

lemma sigma_add_mul_sigma_sub {C : CMData} [AnalyticInput C] {u v : ℂ}
    (hu : u ∉ C.Λ) (hv : v ∉ C.Λ) : C.σ (u+v)*C.σ (u-v) = (C.wp v-C.wp u)*(C.σ u ^ 2*C.σ v ^ 2) := AnalyticInput.sigmaAddition hu hv
lemma mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq {K : ℂ}
    (hK : ∀ w : ℂ, w + C.t ∉ C.Λ → K*C.σ w^2 = C.translatedX w*C.θ w^2)
    {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    K*(2*C.σ z*deriv C.σ z) = (2*C.translatedY z+C.a₁*C.translatedX z)*C.θ z^2 +
      C.translatedX z*(2*C.θ z*deriv C.θ z) := by
  have hx : DifferentiableAt ℂ C.translatedX z := by fun_prop [translatedX]
  simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow] using
    EqOn.deriv hK C.isOpen_setOf_add_t_notMem hz

lemma sigma_sq_eq_translatedX_mul_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by
  let A := C.translatedX z * C.θ z ^ 2
  let B := C.σ z ^ 2
  have h : EqOn (fun w ↦ A * C.σ w ^ 2) (fun w ↦ B * (C.translatedX w * C.θ w ^ 2))
      {w : ℂ | w + C.t ∉ C.Λ} := by
    intro w hw
    have hs := C.theta_add_mul_theta_sub hw z
    rw [add_comm w z, ← neg_sub z w, C.theta_neg] at hs
    dsimp [A, B]
    linear_combination C.theta_add_mul_theta_sub hz w - hs
  have h' : EqOn (fun w ↦ A * (2 * C.σ w * deriv C.σ w))
      (fun w ↦ B * ((2 * C.translatedY w + C.a₁ * C.translatedX w) * C.θ w ^ 2 +
        C.translatedX w * (2 * C.θ w * deriv C.θ w))) {w : ℂ | w + C.t ∉ C.Λ} := by
    intro w hw
    change w + C.t ∉ C.Λ at hw
    have hx : DifferentiableAt ℂ C.translatedX w := by fun_prop [translatedX]
    simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow] using
      h.deriv C.isOpen_setOf_add_t_notMem hw
  have h_second := h'.deriv C.isOpen_setOf_add_t_notMem
    (show (0 : ℂ) + C.t ∉ C.Λ by simpa using C.t_notMem)
  have hx0 : DifferentiableAt ℂ C.translatedX 0 := by
    fun_prop (disch := simp [C.t_notMem]) [translatedX]
  have hab : A * 2 = B * 2 := by
    simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_pow, deriv_fun_add,
      show C.translatedX 0 = 0 by simp [translatedX]] using h_second
  change B = A
  linear_combination -hab / 2

lemma sigma_two_mul_eq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ (2 * z) = deriv C.translatedX z * C.θ z ^ 4 := by
  have addition : ∀ a b : ℂ, C.σ (a+b) * C.σ (a-b) =
      C.σ a ^ 2 * C.θ b ^ 2 - C.θ a ^ 2 * C.σ b ^ 2 := by
    intro a b
    revert a
    refine C.eq_of_eq_off_lattice 0 (by fun_prop) (by fun_prop) fun a ha ↦ ?_
    rw [add_zero] at ha
    revert b
    refine C.eq_of_eq_off_lattice 0 (by fun_prop) (by fun_prop) fun b hb ↦ ?_
    rw [add_zero] at hb
    rw [sigma_add_mul_sigma_sub ha hb, C.theta_sq ha, C.theta_sq hb]
    ring
  have hd := congrArg (fun f : ℂ → ℂ ↦ deriv f z) (funext (addition z))
  have hw : -C.σ (z+z) = C.σ z ^ 2 * (2 * C.θ z * deriv C.θ z) -
      C.θ z ^ 2 * (2 * C.σ z * deriv C.σ z) := by
    simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub, deriv_fun_pow, deriv_comp_const_sub]
      using hd
  have hs := C.mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq
    (K := 1) (fun w h ↦ by simpa using C.sigma_sq_eq_translatedX_mul_theta_sq h) hz
  rw [one_mul, ← C.deriv_translatedX] at hs
  rw [two_mul]
  linear_combination -hw + (C.θ z)^2 * hs -
    (2 * C.θ z * deriv C.θ z) * C.sigma_sq_eq_translatedX_mul_theta_sq hz

#print axioms sigma_sq_eq_translatedX_mul_theta_sq
#print axioms sigma_two_mul_eq
end CMData
end SourceInterfaces
