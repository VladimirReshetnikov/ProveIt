import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Function.Iterate

/-! A lift to two copies of a graded space with square-zero carry.
Write (x,y) for x + ε y. Finite dimensionality and factorials are unnecessary. -/
namespace CarryExact
open Function

variable {V : Type*} [Zero V] (D : V → V) (L : V × V → V × V)
variable (reduce : ∀ u, (L u).1 = D u.1)
variable (carry : ∀ y, L (0,y) = (0,D y))

omit [Zero V] in
include reduce in
private theorem reduce_iter (u : V × V) (k : ℕ) : (L^[k] u).1 = D^[k] u.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply' D, reduce, ih]

include carry in
private theorem carry_iter (y : V) (k : ℕ) : L^[k] (0,y) = (0,D^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply' D, ih, carry]

include reduce carry in
/-- If L^p is exactly multiplication by ε, the coefficient of ε in L^k(x,0)
is a preimage under D^(p-k) whenever D^k x = 0. The formula preserves the
degree indicated by the k applications of L. -/
theorem explicit_lift {p k : ℕ} (hk : k ≤ p)
    (period : ∀ x : V, L^[p] (x,0) = (0,x)) {x : V} (hx : D^[k] x = 0) :
    D^[p-k] (L^[k] (x,0)).2 = x := by
  have hz : (L^[k] (x,0)).1 = 0 := (reduce_iter D L reduce _ _).trans hx
  have hxy : L^[k] (x,0) = (0,(L^[k] (x,0)).2) := Prod.ext hz rfl
  have h := period x
  rw [← Nat.sub_add_cancel hk, iterate_add_apply, hxy, carry_iter D L carry] at h
  exact congrArg Prod.snd h

include reduce in
/-- The same lift gives nilpotence on reduction. -/
theorem reduced_period {p : ℕ} (period : ∀ x : V, L^[p] (x,0) = (0,x)) (x : V) :
    D^[p] x = 0 :=
  (reduce_iter D L reduce (x,0) p).symm.trans (congrArg Prod.fst (period x))

#print axioms explicit_lift
#print axioms reduced_period
end CarryExact
