import New.Spanning.RemainingTerms.Discriminants
import ConsecutiveZeta

/-! The consecutive-product estimate for the submodule zeta used in the
lattice count. The source's rank-zero estimate and rank-one extension
inequality suffice. -/

noncomputable section

open ENNReal

namespace New.Filling

theorem submoduleZeta_pi_le_product {R : Type*} [CommRing R]
    (principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal) (r μ : ℕ) :
    submoduleZeta R (Fin r → R) (r + μ) ≤
      ∏ j ∈ Finset.range r, submoduleZeta R R (j + μ + 1) := by
  apply ConsecutiveZeta.bound (fun rank s ↦ submoduleZeta R (Fin rank → R) s)
    (submoduleZeta R R)
  · intro s
    simpa using submoduleZeta_pi_le principal 0 s
  · intro n s
    exact (submoduleZeta_le_of_surjective
      (Fin.consLinearEquiv R fun _ : Fin (n + 1) ↦ R).surjective (s + 1)).trans
        (submoduleZeta_prod_le principal s)

end New.Filling

#print axioms New.Filling.submoduleZeta_pi_le_product
