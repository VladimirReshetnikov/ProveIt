import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Arrays with zero sum on every coordinate line

At each coordinate, `none` denotes a distinguished point and `some a` a
non-distinguished point. Restriction to the interior is an isomorphism over
every commutative ring. No inversion of the size of an axis is used.
-/

namespace RamifiedArray

open Finset

variable {A T R M : Type*} [Fintype A] [CommRing R] [AddCommGroup M] [Module R M]

/-- Take an array of slices in S and require each sum across the new axis to vanish. -/
def addAxis (S : Submodule R (T → M)) : Submodule R (Option A × T → M) where
  carrier := {f | (∀ a : Option A, (fun t ↦ f (a,t)) ∈ S) ∧
    ∀ t, ∑ a : Option A, f (a,t) = 0}
  zero_mem' := ⟨fun _ ↦ S.zero_mem, by simp⟩
  add_mem' hx hy := ⟨fun a ↦ S.add_mem (hx.1 a) (hy.1 a),
    fun t ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2 t, hy.2 t, add_zero]⟩
  smul_mem' c f hf := ⟨fun a ↦ S.smul_mem c (hf.1 a),
    fun t ↦ by simp only [Pi.smul_apply, ← Finset.smul_sum, hf.2 t, smul_zero]⟩

/-- Every missing boundary slice is minus the sum of all other slices. -/
def axisEquiv (S : Submodule R (T → M)) : addAxis (A := A) S ≃ₗ[R] (A → S) where
  toFun f a := ⟨fun t ↦ f.1 (some a,t), f.2.1 (some a)⟩
  invFun g := ⟨fun (a,t) ↦ (match a with
      | none => -(∑ a : A, g a : S)
      | some a => g a).val t, by
    refine ⟨fun a ↦ ?_, fun t ↦ ?_⟩
    · cases a with
      | none => exact (-(∑ a : A, g a : S)).property
      | some a => exact (g a).property
    · simp [Fintype.sum_option]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    obtain ⟨a,t⟩ := x
    cases a with
    | some _ => rfl
    | none =>
      have h := f.2.2 t
      rw [Fintype.sum_option] at h
      simpa using (eq_neg_of_add_eq_zero_left h).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A recursive finite product with an explicit nullary grid. -/
def Grid (B : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => B × Grid B n

/-- The submodule of arrays with zero sum along each coordinate line. -/
def balanced (A R M : Type*) [Fintype A] [CommRing R] [AddCommGroup M] [Module R M] :
    (n : ℕ) → Submodule R (Grid (Option A) n → M)
  | 0 => ⊤
  | n + 1 => addAxis (balanced A R M n)

/-- Uncurry the function of two grid coordinates. -/
def uncurryGrid {B C : Type*} : (B → C → M) ≃ₗ[R] (B × C → M) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction to the interior of the full grid. -/
def interiorEquiv (A R M : Type*) [Fintype A] [CommRing R] [AddCommGroup M] [Module R M] :
    (n : ℕ) → balanced A R M n ≃ₗ[R] (Grid A n → M)
  | 0 => Submodule.topEquiv
  | n + 1 =>
    (axisEquiv (A := A) (balanced A R M n)).trans
      ((LinearEquiv.piCongrRight fun _ : A ↦ interiorEquiv A R M n).trans
        uncurryGrid)

/-- The rectangular generator with opposite corners 0 and a, carrying the vector v. -/
def box [DecidableEq A] (v : M) :
    (n : ℕ) → Grid A n → Grid (Option A) n → M
  | 0, _, _ => v
  | n + 1, (_, t), (none, u) => -(box v n t u)
  | n + 1, (a, t), (some b, u) => if b = a then box v n t u else 0

/-- Each rectangular generator is ramified. -/
theorem box_mem [DecidableEq A] (v : M) (n : ℕ) (a : Grid A n) :
    box v n a ∈ balanced A R M n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨a,t⟩ := a
    constructor
    · rintro (_|b)
      · exact (balanced A R M n).neg_mem (ih t)
      · by_cases h : b = a
        · simpa [box, h] using ih t
        · simp only [box, ite_eq_right h]
          exact (balanced A R M n).zero_mem
    · intro u
      rw [Fintype.sum_option]
      simp [box]

omit [Fintype A] in
/-- Pointwise, a rectangular generator only takes the original vector, its negative, or zero. -/
theorem box_value [DecidableEq A] (v : M) (n : ℕ) (a : Grid A n)
    (x : Grid (Option A) n) : box v n a x = 0 ∨ box v n a x = v ∨ box v n a x = -v := by
  induction n with
  | zero => exact Or.inr (Or.inl rfl)
  | succ n ih =>
    obtain ⟨a,t⟩ := a
    obtain ⟨b,u⟩ := x
    cases b with
    | none =>
      rcases ih t u with hz | hp | hm
      · exact Or.inl (by simp [box, hz])
      · exact Or.inr (Or.inr (by simp [box, hp]))
      · exact Or.inr (Or.inl (by simp [box, hm]))
    | some b =>
      by_cases h : b = a
      · simpa [box, h] using ih t u
      · exact Or.inl (by simp [box, h])

instance gridFintype (B : Type*) [Fintype B] : (n : ℕ) → Fintype (Grid B n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := gridFintype B n; inferInstanceAs (Fintype (B × Grid B n))

theorem card_grid (B : Type*) [Fintype B] (n : ℕ) :
    Fintype.card (Grid B n) = Fintype.card B ^ n := by
  induction n with
  | zero => exact Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun x ↦ by cases x; rfl⟩
  | succ n ih =>
    change Fintype.card (B × Grid B n) = _
    rw [Fintype.card_prod, ih, pow_succ']

theorem finrank_balanced (A F V : Type*) [Fintype A] [Field F]
    [AddCommGroup V] [Module F V] [Module.Free F V] [Module.Finite F V] (n : ℕ) :
    Module.finrank F (balanced A F V n) = Fintype.card A ^ n * Module.finrank F V := by
  rw [(interiorEquiv A F V n).finrank_eq, Module.finrank_pi_fintype]
  simp [card_grid]

/-- Fibres of the lower double-coset level are copies of the bigger level modulo
the lower level whenever all stabilisers at the bigger level are trivial. -/
theorem same_fibre_coset {G : Type*} [Group G] {Γ K H : Subgroup G} (hKH : K ≤ H)
    {g γ h h' k : G}
    (hfree : ∀ u ∈ Γ, g⁻¹ * u * g ∈ H → u = 1)
    (hγ : γ ∈ Γ) (hh : h ∈ H) (hh' : h' ∈ H) (hk : k ∈ K)
    (heq : γ * g * h * k = g * h') : h⁻¹ * h' ∈ K := by
  have hconj : g⁻¹ * γ * g = h' * k⁻¹ * h⁻¹ := by
    calc g⁻¹ * γ * g = g⁻¹ * (γ * g * h * k) * k⁻¹ * h⁻¹ := by group
         _ = _ := by rw [heq]; group
  have hγone := hfree γ hγ (hconj ▸ H.mul_mem (H.mul_mem hh' (H.inv_mem (hKH hk))) (H.inv_mem hh))
  subst γ
  have hhk : h * k = h' := mul_left_cancel (a := g) (by simpa [mul_assoc] using heq)
  simp [← hhk, hk]

#print axioms box_mem
#print axioms box_value
#print axioms interiorEquiv
#print axioms finrank_balanced
#print axioms same_fibre_coset

end RamifiedArray
