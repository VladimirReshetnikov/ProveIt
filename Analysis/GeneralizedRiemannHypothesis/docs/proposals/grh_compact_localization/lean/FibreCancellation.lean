import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Finite-orbit sums for a smooth compact average. The acting group can be infinite.
The labels T run through a finite orbit of test functions, with a representative in H for
each label. Right translations are modelled by the H-equivariant maps rᵢ. -/

namespace FibreCancellation

open Finset

variable {H X T J R : Type*} [Group H] [MulAction H X] [MulAction H T]
  [Fintype T] [Fintype J] [Nonempty J] [Field R] [CharZero R]

omit [CharZero R] in
/-- The unnormalized orbital sum is invariant, since translation permutes its finite labels. -/
theorem orbitSum_invariant (v : T → X → R)
    (hv : ∀ (h : H) (t : T) (x : X), v t (h • x) = v (h⁻¹ • t) x)
    (h : H) (x : X) : (∑ t, v t (h • x)) = ∑ t, v t x := by
  simp_rw [hv]
  exact Equiv.sum_comp (MulAction.toPerm h⁻¹ : Equiv.Perm T) (fun t ↦ v t x)

/-- A common compact averaging subgroup suffices on an invariant fibre.
Only points of the fibre where the original function is nonzero need conjugators. -/
theorem orbitSum_zero_on_fibre (f : X → R) (v : T → X → R) (r : J → X → X)
    (hv : ∀ (h : H) (t : T) (x : X), v t (h • x) = v (h⁻¹ • t) x)
    (hrep : ∀ t, ∃ h : H, ∀ x, v t x = f (h • x))
    (hr : ∀ (i : J) (h : H) (x : X), h • r i x = r i (h • x))
    (hcusp : ∀ x, (∑ i, f (r i x)) = 0)
    (Y : Set X) (hY : ∀ (h : H) {x : X}, x ∈ Y → h • x ∈ Y)
    (hconj : ∀ x ∈ Y, f x ≠ 0 → ∀ i, ∃ h : H, r i x = h • x)
    (x : X) (hx : x ∈ Y) : (∑ t, v t x) = 0 := by
  classical
  by_cases hs : ∃ h : H, f (h • x) ≠ 0
  · obtain ⟨h₀, h₀x⟩ := hs
    let y := h₀ • x
    have hy : y ∈ Y := hY h₀ hx
    have heq (i : J) : (∑ t, v t (r i y)) = ∑ t, v t y := by
      obtain ⟨h, hh⟩ := hconj y hy h₀x i
      rw [hh, orbitSum_invariant v hv]
    have hzero (t : T) : (∑ i, v t (r i y)) = 0 := by
      obtain ⟨h, hh⟩ := hrep t
      simpa only [hh, hr] using (hcusp (h • y))
    have hmul : (Fintype.card J : R) * (∑ t, v t y) = 0 := by
      calc
        _ = ∑ i : J, ∑ t, v t (r i y) := by simp [heq]
        _ = ∑ t, ∑ i, v t (r i y) := Finset.sum_comm
        _ = 0 := by simp [hzero]
    have hcard : (Fintype.card J : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hval := (mul_eq_zero.mp hmul).resolve_left hcard
    rwa [show y = h₀ • x from rfl, orbitSum_invariant v hv] at hval
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    obtain ⟨h, hh⟩ := hrep t
    rw [hh]
    exact not_ne_iff.mp fun hn ↦ hs ⟨h, hn⟩

#print axioms orbitSum_invariant
#print axioms orbitSum_zero_on_fibre

end FibreCancellation
