import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Factorial.Basic

import CartanCore
import CyclicDifference
import CyclicPower

/-! The Weyl preimage stays in the required degree fiber. -/
namespace GradedLift
open Finset CyclicDifference
variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module (ZMod p) V]

def degree (a : Point I p) := ∑ i, a i

def InGrade (r : ZMod p) (f : Point I p → V) := ∀ a, degree a ≠ r → f a = 0

theorem degree_plus (a : Point I p) (i : I) : degree (a + step i) = degree a + 1 := by
  simp [degree, step, Finset.sum_add_distrib]

theorem degree_minus (a : Point I p) (i : I) : degree (a - step i) = degree a - 1 := by
  simp [degree, step, Finset.sum_sub_distrib]

omit [Module (ZMod p) V] in
theorem raise_grade {r : ZMod p} {f : Point I p → V} (h : InGrade r f) :
    InGrade (r + 1) (raise f) := by
  intro a ha
  apply Finset.sum_eq_zero
  intro i _
  apply h
  rw [degree_minus]
  exact fun he => ha (sub_eq_iff_eq_add.mp he)

theorem lower_grade (e : I) {r : ZMod p} {f : Point I p → V} (h : InGrade r f) :
    InGrade (r - 1) (lower e f) := by
  intro a ha
  have hx : degree (a + step e) ≠ r := by
    rw [degree_plus]
    exact fun he => ha (eq_sub_iff_add_eq.mpr he)
  simp [lower, h _ hx]

abbrev Space (I V : Type*) (p : ℕ) := (I → ZMod p) → V

def D : Module.End (ZMod p) (Space I V p) where
  toFun := raise
  map_add' f g := by ext; simp [raise, Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [raise, Finset.smul_sum]

def H (e : I) : Module.End (ZMod p) (Space I V p) where
  toFun := lower e
  map_add' f g := by ext; simp [lower, smul_add]
  map_smul' a f := funext fun x => smul_comm _ a (f (x + step e))

theorem lower_pow_grade (e : I) {r : ZMod p} {f : Point I p → V}
    (hf : InGrade r f) (n : ℕ) : InGrade (r - (n : ZMod p)) ((H e ^ n) f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [Nat.cast_succ, sub_add_eq_sub_sub]
    exact lower_grade e ih

theorem raise_pow_grade {r : ZMod p} {f : Point I p → V}
    (hf : InGrade r f) (n : ℕ) : InGrade (r + (n : ZMod p)) ((D ^ n) f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    rw [Nat.cast_succ, ← add_assoc]
    exact raise_grade ih

/-- For each grade r, any x killed by raising has a preimage of grade r+1
under p-1 raisings. The formula does not use finite dimensionality of V. -/
theorem graded_kernel_lift (e : I) {r : ZMod p} (x : Point I p → V)
    (hgrade : InGrade r x) (hx : D x = 0) :
    ∃ y : Point I p → V, InGrade (r + 1) y ∧ (D ^ (p - 1)) y = x := by
  have hp : p.Prime := Fact.out
  have hfac : (((p-1).factorial : ℕ) : ZMod p) ≠ 0 := by
    have aux (n : ℕ) (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul]
        refine mul_ne_zero ?_ (ih (by omega))
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hn
    exact aux _ (Nat.sub_one_lt hp.ne_zero)
  let c := (((p-1).factorial : ℕ) : ZMod p)⁻¹
  refine ⟨c • (H e ^ (p-1)) x, ?_, ?_⟩
  · have heq : (r - ((p-1 : ℕ) : ZMod p)) = r + 1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one]
      simp
    have hs := lower_pow_grade e hgrade (p-1)
    rw [heq] at hs
    intro a ha
    simp [Pi.smul_apply, hs a ha]
  · have hcomm (f : Point I p → V) : D (H e f) = H e (D f) + f :=
      funext (commutator e f)
    have lift := CartanCore.factorial_lift (k := ZMod p) (V := Space I V p) (D (I := I) (V := V) (p := p)) (H e) hcomm (x := x) hx (p-1)
    rw [map_smul, lift,
      ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul]
    simp [c, hfac]

theorem D_eq_translationSum : (D : Module.End (ZMod p) (Space I V p)) = CyclicPower.raise I p V := by
  ext f a
  exact (CyclicPower.raise_apply I p V f a).symm

/-- Full equality in support coordinates at the degree-r term of the complex. -/
theorem graded_exact (e : I) (hn : p ∣ Fintype.card I) {r : ZMod p}
    (x : Point I p → V) (hgrade : InGrade r x) :
    D x = 0 ↔ ∃ y : Point I p → V, InGrade (r+1) y ∧ (D ^ (p-1)) y = x := by
  refine ⟨graded_kernel_lift e x hgrade, ?_⟩
  rintro ⟨y, _, rfl⟩
  have hnil : (D : Module.End (ZMod p) (Space I V p)) ^ p = 0 := by
    rw [D_eq_translationSum, CyclicPower.raise_pow]
    have hz : (Fintype.card I : ZMod p) = 0 := by simpa only [ZMod.natCast_eq_zero_iff] using hn
    ext f a
    change (Fintype.card I) • f a = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), hz, zero_smul]
  rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, hnil]
  rfl

#print axioms graded_exact
#print axioms graded_kernel_lift
#print axioms raise_pow_grade

end GradedLift
