import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


namespace Framework
open Polynomial
open Function
structure Curve where
  θ : ℂ → ℂ
  translatedX : ℂ → ℂ
  translatedY : ℂ → ℂ
  t : ℂ
  a₁ : ℂ
  Λ : Set ℂ
  theta_eq_zero_iff {z : ℂ} : θ z = 0 ↔ z + t ∈ Λ
  theta_neg (z : ℂ) : θ (-z) = θ z
  translatedX_neg (z : ℂ) : translatedX (-z) = translatedX z
  translatedY_sub_translatedY_neg (z : ℂ) :
    translatedY z - translatedY (-z) = deriv translatedX z
  deriv_translatedX (z : ℂ) :
    deriv translatedX z = 2 * translatedY z + a₁ * translatedX z

namespace Curve
variable (C : Curve) {f : ℂ → ℂ} {m : ℕ}

theorem sourceBody (hf_even : ∀ z, f (-z) = f z)
    (existsRep : ∃ A B : Polynomial ℂ, (∀ i : ℕ, A.coeff i ≠ 0 → 2 * i ≤ m) ∧
      (∀ i : ℕ, B.coeff i ≠ 0 → 2 * i + 3 ≤ m) ∧ ∀ z : ℂ, z + C.t ∉ C.Λ →
      f z = C.θ z ^ m * (A.eval (C.translatedX z) + C.translatedY z * B.eval (C.translatedX z))) :
    ∃ P : Polynomial ℂ, (∀ i : ℕ, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * P.eval (C.translatedX z) := by
  obtain ⟨A, B, hA, hB, he⟩ := existsRep
  refine ⟨A - Polynomial.C (C.a₁/2) * (Polynomial.X * B), fun i hi ↦ ?_, fun z hz ↦ ?_⟩
  · by_contra! hlt
    have hAz : A.coeff i = 0 := by by_contra h; exact hlt.not_ge (hA i h)
    cases i with
    | zero => omega
    | succ i =>
      have hBz : B.coeff i = 0 := by by_contra h; have := hB i h; omega
      simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hAz, hBz] at hi
  · have hn := he (-z) (by rwa [← theta_eq_zero_iff, theta_neg, theta_eq_zero_iff])
    rw [hf_even z, theta_neg, translatedX_neg] at hn
    have hy : C.translatedY z + C.translatedY (-z) = -C.a₁ * C.translatedX z := by
      linear_combination -(C.translatedY_sub_translatedY_neg z) - C.deriv_translatedX z
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination (he z hz + hn + C.θ z ^ m * B.eval (C.translatedX z) * hy) / 2

#print axioms sourceBody
end Curve
end Framework
