import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! An exactness certificate for the raising map in the Cartan argument.
    H is the lowering operator defined by a distinguished coordinate. -/
namespace CartanCore

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable (D H : Module.End k V)

/-- The Weyl relation on a vector killed by D. -/
theorem commute_on_kernel (h : ∀ v, D (H v) = H (D v) + v)
    {x : V} (hx : D x = 0) (n : ℕ) :
    D ((H ^ (n + 1)) x) = (n + 1) • ((H ^ n) x) := by
  induction n with
  | zero => simp [h, hx]
  | succ n ih =>
    rw [pow_succ' H (n+1), Module.End.mul_apply, h, ih, map_nsmul]
    rw [← Module.End.mul_apply, ← pow_succ' H n]
    exact (succ_nsmul _ _).symm

/-- In particular, (p-1)! times a kernel vector has an explicit preimage. -/
theorem factorial_lift (h : ∀ v, D (H v) = H (D v) + v)
    {x : V} (hx : D x = 0) (n : ℕ) :
    (D ^ n) ((H ^ n) x) = n.factorial • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ D n, Module.End.mul_apply, commute_on_kernel D H h hx n,
      map_nsmul, ih, Nat.factorial_succ, mul_nsmul]
    exact smul_comm _ _ _

/-- Any linear operators satisfying the Weyl relation with D^p=0 give
    ker D = range D^(p-1) in characteristic p. -/
theorem kernel_eq_range {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : ∀ v, D (H v) = H (D v) + v) (hnil : D ^ p = 0) :
    LinearMap.ker D = LinearMap.range (D ^ (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hfac : (((p-1).factorial : ℕ) : k) ≠ 0 := by
    have aux (n : ℕ) (hn : n < p) : (n.factorial : k) ≠ 0 := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul]
        refine mul_ne_zero ?_ (ih (by omega))
        rw [Ne, CharP.cast_eq_zero_iff k p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
    exact aux _ (Nat.sub_one_lt hp.ne_zero)
  ext x
  constructor
  · intro hx
    have hx' : D x = 0 := hx
    refine ⟨(((p-1).factorial : ℕ) : k)⁻¹ • (H ^ (p-1)) x, ?_⟩
    rw [map_smul, factorial_lift D H h hx', ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hfac, one_smul]
  · rintro ⟨y, rfl⟩
    change D ((D ^ (p-1)) y) = 0
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.one_le, hnil]
    rfl

#print axioms kernel_eq_range

end CartanCore
