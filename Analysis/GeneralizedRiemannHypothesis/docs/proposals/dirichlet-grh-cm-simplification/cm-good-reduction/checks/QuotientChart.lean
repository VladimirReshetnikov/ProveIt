import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The algebraic quotient chart, independent of the analytic lattice identification. -/
namespace LandenQuotient

variable {K : Type*} [Field K]

/-- The explicit chart carries a point away from the kernel to the quotient cubic. -/
theorem chart {A B x y : K} (hx : x ≠ 0) (curve : y ^ 2 = x * (x ^ 2 + A*x + B)) :
    let X := x + A + B/x
    let Y := y * (1 - B/x^2)
    Y ^ 2 = X * (X ^ 2 - 2*A*X + A^2 - 4*B) := by
  dsimp only
  rw [mul_pow, curve]
  field_simp [hx]
  ring

/-- The symmetric functions of the two nonzero target roots determine
the square difference divided by their product. -/
theorem target_ratio {A B T U : K} (ht : T ≠ 0) (hu : U ≠ 0)
    (hs : T + U = 2*A) (hp : T*U = A^2 - 4*B) :
    (1-U/T)^2 / (U/T) = 16*B/(T*U) := by
  have diff : (T-U)^2 = 16*B := calc
    (T-U)^2 = (T+U)^2 - 4*(T*U) := by ring
    _ = 16*B := by rw [hs, hp]; ring
  calc (1-U/T)^2 / (U/T) = (T-U)^2 / (T*U) := by field_simp [ht,hu]
    _ = 16*B/(T*U) := by rw [diff]

/-- In the translated coordinates A=2f-h, B=w-1, the target-root product is 1/w. -/
theorem root_product {f h w : K} (hi : f*h = 1) (hw : w = f^2) :
    (2*f - h)^2 - 4*(w-1) = 1/w := by
  subst w
  calc (2*f - h)^2 - 4*(f^2-1) = h^2 := by linear_combination -4 * hi
    _ = 1/f^2 := by
      apply (eq_div_iff (pow_ne_zero 2 (left_ne_zero_of_mul (hi.trans_ne one_ne_zero)))).mpr
      linear_combination (f*h+1) * hi

/-- The marked affine chart yields the Landen relation after eliminating the target roots. -/
theorem marked_relation {f h w T U v : K} (hi : f*h = 1) (hw : w = f^2)
    (hs : T+U = 2*(2*f-h)) (hp : T*U = (2*f-h)^2 - 4*(w-1)) (hv : v = 1-U/T) :
    v^2 = 16*w*(w-1)*(1-v) := by
  have hfn := left_ne_zero_of_mul (hi.trans_ne one_ne_zero)
  have hwn : w ≠ 0 := hw.trans_ne (pow_ne_zero 2 hfn)
  have hpu := hp.trans (root_product hi hw)
  have hn : T*U ≠ 0 := hpu.trans_ne (one_div_ne_zero hwn)
  have ht := left_ne_zero_of_mul hn
  have hu := right_ne_zero_of_mul hn
  have hr := target_ratio ht hu hs hp
  rw [hpu] at hr
  have h0 := (div_eq_iff (div_ne_zero hu ht)).mp hr
  subst v
  simpa [mul_comm, mul_left_comm, mul_assoc] using h0

#print axioms chart
#print axioms target_ratio
#print axioms root_product
#print axioms marked_relation
end LandenQuotient
