import CyclicPower
import Mathlib.Tactic.Abel

/-! The conjugates of the zero-coordinate projector partition the full
coefficient space. The displayed powers use the same forward shift as D. -/
namespace SliceSweep

open Finset
variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod p) V]

abbrev Pt (I : Type*) (p : ℕ) := I → ZMod p
abbrev Op (I V : Type*) (p : ℕ) [AddCommGroup V] [Module (ZMod p) V] :=
  Module.End (ZMod p) (Pt I p → V)

def unitStep (e : I) : Pt I p := Pi.single e 1

def shift (e : I) : Op I V p := CyclicPower.translate I p V (unitStep e)

def project (e : I) : Op I V p where
  toFun f a := if a e = 0 then f a else 0
  map_add' f g := by ext a; by_cases h : a e = 0 <;> simp [h]
  map_smul' c f := by ext a; by_cases h : a e = 0 <;> simp [h]

omit [Fact p.Prime] [Fintype I] in
theorem shift_pow_apply (e : I) (n : ℕ) (f : Pt I p → V) (a : Pt I p) :
    (shift e ^ n) f a = f (a - n • unitStep e) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift e ^ n) f (a - unitStep e) = _
    rw [ih, succ_nsmul]
    abel_nf

omit [Fintype I] in
theorem single_slice (e : I) (f : Pt I p → V) (a : Pt I p) {j : ℕ} (hj : j < p) :
    ((shift e ^ (p - 1 - j) * (shift e * project e) * shift e ^ j : Op I V p) f) a =
      if (j : ZMod p) = -(a e) then f a else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlen : p - 1 - j + 1 = p - j := by omega
  have hnil : p • (unitStep e : Pt I p) = 0 := by
    ext i
    simp [nsmul_eq_mul]
  have hpt : a - (p - j) • unitStep e - j • unitStep e = a := by
    rw [← sub_add_eq_sub_sub, ← add_nsmul, Nat.sub_add_cancel hj.le, hnil, sub_zero]
  have hdeg : (a - (p - j) • unitStep e : Pt I p) e = a e + (j : ZMod p) := by
    simp [unitStep, Nat.cast_sub hj.le, nsmul_eq_mul]
  rw [← mul_assoc (shift e ^ _) (shift e) (project e), ← pow_succ, hlen]
  change (shift e ^ (p-j)) (project e ((shift e ^ j) f)) a = _
  rw [shift_pow_apply]
  change (if (a - (p-j) • unitStep e : Pt I p) e = 0 then _ else _) = _
  rw [hdeg, shift_pow_apply, hpt]
  simp only [add_eq_zero_iff_neg_eq, eq_comm (a := -(a e))]

omit [Fintype I] in
/-- Exact endomorphism identity, including all wraps of the chosen
coordinate and arbitrary coefficient-valued functions. -/
theorem slice_sweep (e : I) :
    (∑ j ∈ range p, (shift e ^ (p - 1 - j) * (shift e * project e) * shift e ^ j : Op I V p)) = 1 := by
  ext f a
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  rw [sum_congr rfl (fun j hj => single_slice e f a (mem_range.mp hj))]
  let j₀ := (-(a e)).val
  have hj₀ : j₀ < p := ZMod.val_lt _
  rw [sum_eq_single_of_mem j₀ (mem_range.mpr hj₀)]
  · simp [j₀]
  · intro j hj hne
    have hcast : (j : ZMod p) ≠ -(a e) := by
      intro he
      apply hne
      simpa [j₀, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
    simp [hcast]

omit [Fact p.Prime] [Fintype I] in
theorem commute_shifts (i e : I) : Commute (shift (p := p) (V := V) i) (shift e) := by
  ext f a
  change f (a - unitStep i - unitStep e) = f (a - unitStep e - unitStep i)
  rw [sub_right_comm]

omit [Fact p.Prime] [Fintype I] in
theorem commute_project_of_ne {i e : I} (hne : i ≠ e) :
    Commute (shift (p := p) (V := V) i) (project e) := by
  ext f a
  change (if (a - unitStep i : Pt I p) e = 0 then _ else 0) =
    (if a e = 0 then _ else 0)
  simp [unitStep, Pi.single_eq_of_ne hne.symm, shift, CyclicPower.translate]

#print axioms slice_sweep
#print axioms commute_project_of_ne

end SliceSweep
