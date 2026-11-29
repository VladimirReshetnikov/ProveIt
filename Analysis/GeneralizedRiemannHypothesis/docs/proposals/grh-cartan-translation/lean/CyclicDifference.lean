import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! The cyclic translation and its lowering operator in function coordinates.
    The type I is finite and inhabited by the distinguished coordinate e. -/
namespace CyclicDifference
open Finset
variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module (ZMod p) V]
abbrev Point (I : Type*) (p : ℕ) := I → ZMod p

def step (i : I) : Point I p := Pi.single i 1

def raise (f : Point I p → V) (a : Point I p) : V := ∑ i : I, f (a - step i)
def lower (e : I) (f : Point I p → V) (a : Point I p) : V :=
  -(a e + 1) • f (a + step e)

omit [Fact p.Prime] in
theorem commutator (e : I) (f : Point I p → V) (a : Point I p) :
    raise (lower e f) a = lower e (raise f) a + f a := by
  classical
  have term (i : I) :
      lower e f (a - step i) =
        -(a e + 1) • f (a + step e - step i) + (if i = e then f a else 0) := by
    rw [lower, show a - step i + step e = a + step e - step i by abel]
    by_cases hi : i = e
    · subst i
      simp only [Pi.sub_apply, step, Pi.single_eq_same, add_sub_cancel_right,
        ite_true, sub_add_cancel, neg_add, add_smul, neg_one_smul]
      abel
    · simp [step, hi]
  change (∑ i, lower e f (a - step i)) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [lower, raise, Finset.smul_sum]

#print axioms commutator

end CyclicDifference
