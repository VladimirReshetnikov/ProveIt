import Mathlib.GroupTheory.GroupAction.Defs

/-! An ordered basis gives multiple equally weighted encodings of its subspace.
These statements isolate the finite multiplicity argument for any acting group. -/
namespace TraceLattice

variable {G X I : Type*} [Group G] [MulAction G X]

def transformed (v : I → X) (p : (I ≃ I) × (I → G)) (i : I) : X :=
  p.2 i • v (p.1 i)

/-- Free actions on the selected entries and distinct scalar orbits give unique
permutation and unique coefficients. For a basis the lines are distinct. -/
theorem transformed_injective (v : I → X)
    (orbits : ∀ i j (a b : G), a • v i = b • v j → i = j)
    (free : ∀ i, Function.Injective (fun a : G => a • v i)) :
    Function.Injective (transformed (G := G) v) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ h
  have h' (i : I) : a i • v (p i) = b i • v (q i) := congrFun h i
  have hp : p = q := Equiv.ext fun i => orbits (p i) (q i) (a i) (b i) (h' i)
  subst q
  exact Prod.ext rfl (funext fun i => free (p i) (h' i))

#print axioms transformed_injective
end TraceLattice
