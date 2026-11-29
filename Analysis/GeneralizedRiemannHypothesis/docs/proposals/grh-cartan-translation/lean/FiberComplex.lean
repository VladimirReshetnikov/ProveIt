import GradedLift
import ExactPair

/-! Both exactness assertions for the concrete degree-fiber complex. -/
namespace FiberComplex
open GradedLift CyclicDifference
variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module (ZMod p) V]

/-- Functions extended by zero away from the degree-r fiber. -/
def component (I V : Type*) [Fintype I] [AddCommGroup V] [Module (ZMod p) V] (r : ZMod p) :
    Submodule (ZMod p) (Space I V p) where
  carrier := InGrade r
  zero_mem' _ _ := rfl
  add_mem' hf hg a ha := by simp [hf a ha, hg a ha]
  smul_mem' c _ hf a ha := by simp [hf a ha]

/-- A single translation identifies adjacent components as sets. -/
def shiftEquiv (e : I) (r : ZMod p) : component I V r ≃ component I V (r + 1) where
  toFun f := ⟨fun a => f.val (a - step e), fun a ha =>
    f.property _ (fun he => ha (sub_eq_iff_eq_add.mp ((degree_minus a e).symm.trans he)))⟩
  invFun f := ⟨fun a => f.val (a + step e), fun a ha =>
    f.property _ (fun he => ha (add_right_cancel ((degree_plus a e).symm.trans he)))⟩
  left_inv f := by apply Subtype.ext; funext a; simp
  right_inv f := by apply Subtype.ext; funext a; simp

/-- Raising restricts to the forward arrow of the complex. -/
def forward (r : ZMod p) : component I V r →+ component I V (r + 1) where
  toFun f := ⟨D f.val, raise_grade f.property⟩
  map_zero' := Subtype.ext (map_zero D)
  map_add' f g := Subtype.ext (map_add D f.val g.val)

/-- p-1 raisings map the next component back to the original. -/
def back (r : ZMod p) : component I V (r + 1) →+ component I V r where
  toFun f := ⟨(D ^ (p-1)) f.val, by
    have hg := raise_pow_grade f.property (p-1)
    rwa [Nat.cast_sub (Fact.out : p.Prime).one_le, ZMod.natCast_self, Nat.cast_one,
      zero_sub, add_neg_cancel_right] at hg⟩
  map_zero' := Subtype.ext (map_zero (D ^ (p-1)))
  map_add' f g := Subtype.ext (map_add (D ^ (p-1)) f.val g.val)

theorem pow_apply (x : Space I V p) : (D ^ p) x = (Fintype.card I : ZMod p) • x := by
  rw [D_eq_translationSum, CyclicPower.raise_pow]
  change Fintype.card I • x = _
  rw [Nat.cast_smul_eq_nsmul]

/-- Away from the group order the same two arrows are inverse up to the unit |I|. -/
theorem bijective_forward (hn : ¬ p ∣ Fintype.card I) (r : ZMod p) :
    Function.Bijective (forward (I := I) (V := V) r) := by
  let c : ZMod p := Fintype.card I
  have hc : c ≠ 0 := by simpa only [c, ne_eq, ZMod.natCast_eq_zero_iff] using hn
  have left (x : component I V r) : back r (forward r x) = c • x := by
    apply Subtype.ext
    change (D ^ (p-1)) (D x.val) = c • x.val
    rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    exact pow_apply _
  have right (y : component I V (r+1)) : forward r (back r y) = c • y := by
    apply Subtype.ext
    change D ((D ^ (p-1)) y.val) = c • y.val
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    exact pow_apply _
  constructor
  · intro x y he
    have scaled := congrArg (back r) he
    rw [left, left] at scaled
    simpa [smul_smul, hc] using congrArg (fun z => c⁻¹ • z) scaled
  · intro y
    refine ⟨back r (c⁻¹ • y), ?_⟩
    rw [right, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Equality of kernels and images at both terms, for any r.
The arrows use only the translation sum. The coordinate e proves exactness. -/
theorem exact_at_both_terms [Finite V] (e : I) (hn : p ∣ Fintype.card I) (r : ZMod p) :
    (forward (I := I) (V := V) r).ker = (back r).range ∧ (back (I := I) (V := V) r).ker = (forward (I := I) (V := V) r).range := by
  have h₀ : (forward (I := I) (V := V) r).ker = (back r).range := by
    ext x
    change forward r x = 0 ↔ ∃ y, back r y = x
    constructor
    · intro hx
      obtain ⟨y, hy, heq⟩ := (graded_exact e hn x.val x.property).mp (congrArg Subtype.val hx)
      exact ⟨⟨y,hy⟩, Subtype.ext heq⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext ((graded_exact e hn _ (back r y).property).mpr ⟨y.val,y.property,rfl⟩)
  refine ⟨h₀, CartanShortening.exact_other_term (C₀ := component I V r) (C₁ := component I V (r+1)) (forward (I := I) (V := V) r) (back (I := I) (V := V) r)
    (Nat.card_congr (shiftEquiv (V := V) e r)) h₀ ?_⟩
  rintro _ ⟨u,rfl⟩
  change back r (forward r u) = 0
  apply Subtype.ext
  change (D ^ (p-1)) (D u.val) = 0
  have hz : (Fintype.card I : ZMod p) = 0 := by simpa only [ZMod.natCast_eq_zero_iff] using hn
  rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
    pow_apply, hz, zero_smul]

#print axioms bijective_forward
#print axioms exact_at_both_terms

end FiberComplex
