import New.UpperBound.Divisibility.OffOrbitSchurSymmetricPowers

/-!
# The same transition in the source integral coefficient ring
-/

noncomputable section

namespace New.Columns

open Matrix Data

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {P : Parameters} {D : Data P} {S : D.Φ → Prop} [DecidablePred S]

/-- The source factorization is valid before the coefficient map to
complex numbers. Its two sides can then be reduced in the same
marked residue ring as the original determinant. -/
theorem exists_integral_off_orbit_schur_symPow {R : Type} [CommRing R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) (q : D.X 0 ≃ Fin D.k) :
    let Active := {τ : Subtype S // τ.val ∈ D.aPlaces}
    ∃ A : WeylIndex (D.X 0) (fun τ : Subtype S ↦ D.columnCount τ) →
        Active → Monomials (Fin D.k) D.a,
      ∀ (z : Subtype S → Matrix (D.X 0) (D.X 0) R)
        (i j : WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ),
        schur (fun τ : Subtype S ↦ D.columnCount τ) z i j =
          ∏ τ : Active, symPowMatrix D.a ((z τ.val)ᵀ.submatrix q.symm q.symm) (A j τ) (A i τ) := by
  obtain ⟨A, hA⟩ := exists_active_off_orbit_schur_symPow (S := S) q
  refine ⟨A, fun z i j ↦ hφ ?_⟩
  rw [map_schur (.refl), hA, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← Matrix.map_apply (f := φ), ← symPowMatrix_map]
  rfl

end New.Columns

end
