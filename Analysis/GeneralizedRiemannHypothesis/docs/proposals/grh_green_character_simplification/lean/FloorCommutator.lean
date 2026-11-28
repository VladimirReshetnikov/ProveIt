import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An abstraction of a complex Heisenberg floor restricted to the line through a
fixed horizontal vector and the line through a fixed central vector. Here n(a,b)
denotes the point with horizontal coordinate a v and central coordinate b t.
The restriction to rational a,b suffices. -/
namespace FloorCommutator
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Along a fixed real line the alternating Heisenberg term vanishes. A dilation
of the line with weights 1 and 2 yields an explicit commutator. -/
theorem one_floor (n : ℚ → ℚ → G) (D : G)
    (mul_line : ∀ a b c e, n a b * n c e = n (a+c) (b+e))
    (dilate : ∀ a b, D * n a b * D⁻¹ = n (2*a) (4*b)) :
    ⁅D, n 1 (1/3)⁆ = n 1 1 := by
  rw [commutatorElement_def, dilate]
  have h : n 1 1 * n 1 (1/3) = n (2*1) (4*(1/3)) := by
    rw [mul_line]
    norm_num
  rw [← h, mul_inv_cancel_right]

/-- An arbitrary abelian character of the normalizer kills the floor. -/
theorem map_one_floor {A : Type*} [CommGroup A] (χ : G →* A)
    (n : ℚ → ℚ → G) (D : G)
    (mul_line : ∀ a b c e, n a b * n c e = n (a+c) (b+e))
    (dilate : ∀ a b, D * n a b * D⁻¹ = n (2*a) (4*b)) :
    χ (n 1 1) = 1 := by
  rw [← one_floor n D mul_line dilate, map_commutatorElement, commutatorElement_def]
  simp

end FloorCommutator

#print axioms FloorCommutator.one_floor
#print axioms FloorCommutator.map_one_floor

namespace FloorCommutator.Coordinates
/-! Fix v and a skew central parameter t. For each coordinate i of the middle
space record x, w_i, <v,w>, y. Writing c = <v,v>/2 and z = v_i gives these
formulas simultaneously for every i, with arbitrary scalar entries. -/
variable {K : Type*} [Field K]

structure State (K : Type*) where
  first : K
  middle : K
  pairing : K
  last : K
  deriving DecidableEq

def point (z c t a b : K) (s : State K) : State K :=
  ⟨s.first - a * s.pairing + (b * t - a^2 * c) * s.last,
    s.middle + a * z * s.last, s.pairing + 2 * c * a * s.last, s.last⟩

def diag (a : K) (s : State K) : State K :=
  ⟨a * s.first, s.middle, s.pairing, s.last / a⟩

theorem collinear (z c t a b e f : K) (s : State K) :
    point z c t a b (point z c t e f s) = point z c t (a+e) (b+f) s := by
  cases s
  simp [point]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem diagonal (z c t a b r : K) (hr : r ≠ 0) (s : State K) :
    diag r (point z c t a b s) = point z c t (r*a) (r^2*b) (diag r s) := by
  cases s
  simp [diag, point]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end FloorCommutator.Coordinates

#print axioms FloorCommutator.Coordinates.collinear
#print axioms FloorCommutator.Coordinates.diagonal
