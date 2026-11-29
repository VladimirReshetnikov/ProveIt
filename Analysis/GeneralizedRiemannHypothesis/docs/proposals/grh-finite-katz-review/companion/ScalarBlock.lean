import PencilCore

/-! Compression of a polynomial matrix annihilator at a simple zero of its
    constant coefficient. The central polynomial variable is t-cᵢ. -/

namespace PencilCore
open Polynomial

/-- Apply a left block and an inverse column to the relation a+bY+YRY=0.
    The quadratic term then has a double zero, so its linear coefficient drops out.
    The entries a₁ and b₀ give the desired scalar-block equation. -/
theorem scalar_block_coefficient {A : Type*} [Ring A] (P B : A)
    (idempotent : P * P = P)
    (a b Y R L : A[X]) (ha : Commute (C P) a) (hb : Commute (C P) b)
    (hrow : C P * Y = L * X)
    (hcol : Y * C (B * P) = C P * X)
    (h : a + b*Y + Y*R*Y = 0) :
    a.coeff 1 * (P * (B * P)) + b.coeff 0 * P = 0 := by
  have h₀ : C P * a * C (B*P) = a * C (P*(B*P)) := by
    rw [ha.eq, mul_assoc, ← map_mul]
  have h₁ : C P * (b*Y) * C (B*P) = (b*C P)*X := by
    rw [← mul_assoc (C P), hb.eq, mul_assoc b (C P), mul_assoc b,
      mul_assoc (C P), hcol, ← mul_assoc (C P), ← map_mul, idempotent, mul_assoc]
  have h₂ : C P * (Y*R*Y) * C (B*P) = (L * R * C P) * X^2 := by
    calc
      _ = (C P * Y) * R * (Y * C (B * P)) := by simp only [mul_assoc]
      _ = L * (X * R) * (C P * X) := by rw [hrow, hcol]; simp only [mul_assoc]
      _ = (L * R) * (X * C P) * X := by rw [@X_mul _ _ R]; simp only [mul_assoc]
      _ = _ := by rw [@X_mul _ _ (C P), pow_two]; simp only [mul_assoc]
  have hz : a * C (P*(B*P)) + (b*C P)*X + (L*R*C P)*X^2 = 0 := by
    rw [← h₀, ← h₁, ← h₂, ← add_mul, ← add_mul, ← mul_add, ← mul_add, h, mul_zero, zero_mul]
  have hc := congrArg (fun v : A[X] ↦ v.coeff 1) hz
  change (a * C (P*(B*P)) + (b*C P)*X + (L*R*C P)*X^2).coeff 1 = (0:A[X]).coeff 1 at hc
  simp only [coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_pow', coeff_zero] at hc
  simpa using hc

end PencilCore
#print axioms PencilCore.scalar_block_coefficient
