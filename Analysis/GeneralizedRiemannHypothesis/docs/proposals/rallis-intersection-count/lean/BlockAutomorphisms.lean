import Mathlib.LinearAlgebra.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! # A lower bound for the order of the automorphism group of a direct sum

If A and B are finite modules, the fraction of invertible endomorphisms of
their product is at least the product of the two fractions for A and B. The
first inequality bounds the numerator. The denominator factors by writing
an arbitrary endomorphism as a two-by-two block matrix, yielding the
cross-multiplied inequality at the end of the file. Iteration for cyclic
modules gives the lower bound used in the inert shell estimate.
-/

namespace RallisShell

variable {R A B : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

/-- Build an automorphism from two invertible pivots and arbitrary off-diagonal maps. -/
def blockAut (g : A ≃ₗ[R] A) (k : B ≃ₗ[R] B) (u : B →ₗ[R] A) (v : A →ₗ[R] B) :
    (A × B) ≃ₗ[R] (A × B) :=
  (LinearEquiv.prodComm R A B) ≪≫ₗ ((LinearEquiv.refl R B).skewProd g u) ≪≫ₗ
    (LinearEquiv.prodComm R B A) ≪≫ₗ ((LinearEquiv.refl R A).skewProd k v)

theorem blockAut_apply (g : A ≃ₗ[R] A) (k : B ≃ₗ[R] B) (u : B →ₗ[R] A) (v : A →ₗ[R] B)
    (x : A) (y : B) : blockAut g k u v (x,y) = (g x + u y, k y + v (g x + u y)) := rfl

/-- All these choices give distinct automorphisms. -/
theorem blockAut_injective : Function.Injective
    (fun p : (A ≃ₗ[R] A) × (B ≃ₗ[R] B) × (B →ₗ[R] A) × (A →ₗ[R] B) ↦
      blockAut p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨g,k,u,v⟩ ⟨g',k',u',v'⟩ h
  change blockAut g k u v = blockAut g' k' u' v' at h
  have eq_at (x : A) (y : B) := congrArg (fun f : (A × B) ≃ₗ[R] (A × B) ↦ f (x,y)) h
  simp only [blockAut_apply] at eq_at
  have hg : g = g' := LinearEquiv.ext fun x ↦ by simpa using congrArg Prod.fst (eq_at x 0)
  subst g'
  have hu : u = u' := LinearMap.ext fun y ↦ by simpa using congrArg Prod.fst (eq_at 0 y)
  subst u'
  have hv : v = v' := LinearMap.ext fun x ↦ by
    simpa using congrArg Prod.snd (eq_at (g.symm x) 0)
  subst v'
  have hk : k = k' := LinearEquiv.ext fun y ↦ by simpa using congrArg Prod.snd (eq_at 0 y)
  subst k'
  rfl

theorem blockAut_card_le [Finite A] [Finite B] :
    Nat.card (A ≃ₗ[R] A) * (Nat.card (B ≃ₗ[R] B) *
      (Nat.card (B →ₗ[R] A) * Nat.card (A →ₗ[R] B))) ≤ Nat.card ((A × B) ≃ₗ[R] (A × B)) := by
  let : Finite ((A × B) ≃ₗ[R] (A × B)) := Finite.of_injective
    (fun f : (A × B) ≃ₗ[R] (A × B) ↦ (f : A × B → A × B)) DFunLike.coe_injective
  simpa only [Nat.card_prod] using
    Nat.card_le_card_of_injective _ (blockAut_injective (R := R) (A := A) (B := B))

/-- The four entries of a block endomorphism are independent. -/
theorem blockEnd_card :
    Nat.card ((A × B) →ₗ[R] (A × B)) =
      (Nat.card (A →ₗ[R] A) * Nat.card (B →ₗ[R] B)) *
        (Nat.card (B →ₗ[R] A) * Nat.card (A →ₗ[R] B)) := by
  let inputsA : ((A →ₗ[R] A) × (B →ₗ[R] A)) ≃ ((A × B) →ₗ[R] A) :=
    (LinearMap.coprodEquiv ℕ).toEquiv
  let inputsB : ((A →ₗ[R] B) × (B →ₗ[R] B)) ≃ ((A × B) →ₗ[R] B) :=
    (LinearMap.coprodEquiv ℕ).toEquiv
  let outputs : (((A × B) →ₗ[R] A) × ((A × B) →ₗ[R] B)) ≃ ((A × B) →ₗ[R] (A × B)) :=
    (LinearMap.prodEquiv ℕ).toEquiv
  rw [← Nat.card_congr outputs, Nat.card_prod, ← Nat.card_congr inputsA,
    ← Nat.card_congr inputsB, Nat.card_prod, Nat.card_prod]
  rw [Nat.mul_comm (Nat.card (A →ₗ[R] B)) (Nat.card (B →ₗ[R] B))]
  exact mul_mul_mul_comm _ _ _ _

/-- Cross-multiplied form of the lower bound for the fraction of automorphisms. -/
theorem blockAut_fraction_le [Finite A] [Finite B] :
    (Nat.card (A ≃ₗ[R] A) * Nat.card (B ≃ₗ[R] B)) * Nat.card ((A × B) →ₗ[R] (A × B)) ≤
      (Nat.card (A →ₗ[R] A) * Nat.card (B →ₗ[R] B)) * Nat.card ((A × B) ≃ₗ[R] (A × B)) := by
  rw [blockEnd_card]
  calc
    _ = (Nat.card (A →ₗ[R] A) * Nat.card (B →ₗ[R] B)) *
          (Nat.card (A ≃ₗ[R] A) * (Nat.card (B ≃ₗ[R] B) *
            (Nat.card (B →ₗ[R] A) * Nat.card (A →ₗ[R] B)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ blockAut_card_le

end RallisShell

#print axioms RallisShell.blockAut_fraction_le
