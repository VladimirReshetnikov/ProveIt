import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two local consequences of the classical addition laws for sigma and theta. -/
namespace AdditionLaw
open Set Filter
open scoped Topology

theorem compareCoordinates (s t x : ℂ → ℂ) (hs : Differentiable ℂ s) (ht : Differentiable ℂ t)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hx : ∀ w ∈ U, DifferentiableAt ℂ x w)
    (hss : DifferentiableAt ℂ (deriv s) 0) (htt : DifferentiableAt ℂ (deriv t) 0)
    (hxx : DifferentiableAt ℂ (deriv x) 0)
    (s0 : s 0 = 0) (s1 : deriv s 0 = 1) (t0 : t 0 = 1)
    (x0 : x 0 = 0) (x1 : deriv x 0 = 0) (x2 : deriv (deriv x) 0 = 2)
    (heven : ∀ w, t (-w) = t w)
    (addTheta : ∀ z ∈ U, ∀ w, t (z+w) * t (z-w) = t z ^ 2 * (t w ^ 2 - x z * s w ^ 2))
    {z : ℂ} (hz : z ∈ U) : s z ^ 2 = x z * t z ^ 2 := by
  let A := x z * t z ^ 2
  let B := s z ^ 2
  have h : EqOn (fun w ↦ A * s w ^ 2) (fun w ↦ B * (x w * t w ^ 2)) U := by
    intro w hw
    have hsym := addTheta w hw z
    rw [add_comm w z, ← neg_sub z w, heven] at hsym
    dsimp [A,B]
    linear_combination addTheta z hz w - hsym
  have h' : EqOn (fun w ↦ A * (2 * s w * deriv s w))
      (fun w ↦ B * (deriv x w * t w ^ 2 + x w * (2 * t w * deriv t w))) U := by
    intro w hw
    simpa (disch := first | exact hx w hw | fun_prop) [deriv_fun_mul, deriv_fun_pow]
      using h.deriv hU hw
  have h'' := h'.deriv hU h0
  have ha : A * 2 = B * 2 := by
    simpa (disch := first | exact hx 0 h0 | fun_prop) [deriv_fun_mul, deriv_fun_pow,
      deriv_fun_add, s0, s1, t0, x0, x1, x2] using h''
  change B = A
  linear_combination -ha / 2

/-- Remove both exceptional lattice arguments by continuity after canceling the common
Weierstrass term. -/
theorem mixedAddition (s t p : ℂ → ℂ) (e : ℂ) (hs : Continuous s) (ht : Continuous t)
    {D : Set ℂ} (hD : Dense D)
    (wpSigma : ∀ z ∈ D, ∀ w ∈ D,
      s (z+w) * s (z-w) = (p w - p z) * (s z ^ 2 * s w ^ 2))
    (thetaSq : ∀ z ∈ D, t z ^ 2 = (p z - e) * s z ^ 2) :
    ∀ z w, s (z+w) * s (z-w) = s z ^ 2 * t w ^ 2 - t z ^ 2 * s w ^ 2 := by
  intro z w
  have extend (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g)
      (h : EqOn f g D) (u : ℂ) : f u = g u := congrFun (hf.ext_on hD hg h) u
  apply extend (fun a ↦ s (a+w) * s (a-w)) (fun a ↦ s a ^ 2 * t w ^ 2 - t a ^ 2 * s w ^ 2)
      (by fun_prop) (by fun_prop) _ z
  intro a ha
  apply extend (fun b ↦ s (a+b) * s (a-b)) (fun b ↦ s a ^ 2 * t b ^ 2 - t a ^ 2 * s b ^ 2)
      (by fun_prop) (by fun_prop) _ w
  intro b hb
  dsimp
  rw [wpSigma a ha b hb, thetaSq a ha, thetaSq b hb]
  ring

theorem doubleSigma (s t x : ℂ → ℂ) (hs : Differentiable ℂ s) (ht : Differentiable ℂ t)
    {U : Set ℂ} (hU : IsOpen U) (hx : ∀ w ∈ U, DifferentiableAt ℂ x w)
    (s0 : s 0 = 0) (s1 : deriv s 0 = 1)
    (addSigma : ∀ z w, s (z+w) * s (z-w) = s z ^ 2 * t w ^ 2 - t z ^ 2 * s w ^ 2)
    (hsq : ∀ w ∈ U, s w ^ 2 = x w * t w ^ 2) {z : ℂ} (hz : z ∈ U) :
    s (2*z) = deriv x z * t z ^ 4 := by
  have h := congrArg (fun f : ℂ → ℂ ↦ deriv f z) (funext (addSigma z))
  have hw : -(s (z+z)) = s z ^ 2 * (2 * t z * deriv t z) -
      t z ^ 2 * (2 * s z * deriv s z) := by
    simpa (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub, deriv_fun_pow,
      deriv_comp_const_sub, s0, s1] using h
  have hs' : 2 * s z * deriv s z = deriv x z * t z ^ 2 + x z * (2 * t z * deriv t z) := by
    simpa (disch := first | exact hx z hz | fun_prop) [deriv_fun_mul, deriv_fun_pow]
      using EqOn.deriv hsq hU hz
  rw [two_mul]
  linear_combination -hw + (t z)^2 * hs' - (2 * t z * deriv t z) * hsq z hz

/-- The removed phase can be recovered if its independent statement is useful. Here g(t)
is the Gaussian normalization in the twisted value at the origin. -/
theorem fourthPowerPhase (s t g : ℂ → ℂ) (a : ℂ) (ht : t a = 0)
    (hdouble : t (2*a) = t a ^ 4 - s a ^ 4)
    (hg : g (2*a) = g a ^ 4) (hperiod : g (2*a) * t (2*a) = -1) :
    (g a * s a)^4 = 1 := by
  rw [hdouble, ht, hg] at hperiod
  rw [mul_pow]
  linear_combination -hperiod

#print axioms fourthPowerPhase
#print axioms compareCoordinates
#print axioms mixedAddition
#print axioms doubleSigma

end AdditionLaw
