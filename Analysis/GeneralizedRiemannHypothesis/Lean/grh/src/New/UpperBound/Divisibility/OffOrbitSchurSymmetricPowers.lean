import New.UpperBound.Divisibility.HeckeEdges

/-!
# One-row factors in the original off-orbit Schur transition
-/

noncomputable section

namespace New.Columns

open Matrix Finset Data

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {P : Parameters} {D : Data P} {S : D.Φ → Prop} [DecidablePred S]

/-- Every factor of the original transition has one row. A place
outside `aPlaces` contributes degree zero. -/
def offOrbitSchurDegree (τ : D.Φ) : ℕ := if τ ∈ D.aPlaces then D.a else 0

/-- The original Schur basis is indexed by the one-row monomials at
all retained places, and its exact entries are the products of the
corresponding symmetric-power entries. The matrix and the two
basis indices have the original transpose orientation. -/
theorem exists_off_orbit_schur_symPow (q : D.X 0 ≃ Fin D.k) :
    ∃ J : WeylIndex (D.X 0) (fun τ : Subtype S ↦ D.columnCount τ) ≃
        (∀ τ : Subtype S, Monomials (Fin D.k) (offOrbitSchurDegree τ.val)),
      ∀ (z : Subtype S → Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ),
        schur (fun τ : Subtype S ↦ D.columnCount τ) z i j =
          ∏ τ : Subtype S, symPowMatrix (offOrbitSchurDegree τ.val)
            ((z τ)ᵀ.submatrix q.symm q.symm) (J j τ) (J i τ) := by
  have h (τ : Subtype S) := exists_schur_eq_symPowMatrix q
    (b := offOrbitSchurDegree τ.val) (τ := τ.val) rfl
  choose ψ hψ using h
  let J : WeylIndex (D.X 0) (fun τ : Subtype S ↦ D.columnCount τ) ≃
      (∀ τ : Subtype S, Monomials (Fin D.k) (offOrbitSchurDegree τ.val)) :=
    Equiv.piCongrRight fun τ ↦ (Equiv.piUnique _).symm.trans (ψ τ)
  refine ⟨J, fun z i j ↦ ?_⟩
  rw [schur_apply_eq_prod .refl]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have read (a : WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ) :
      J a τ = ψ τ (fun _ ↦ a τ) := by
    change ψ τ ((Equiv.piUnique _).symm (a τ)) = _
    congr 1
  simpa only [read, one_pow, one_mul, one_smul] using hψ τ 1 (z τ) (fun _ ↦ i τ) (fun _ ↦ j τ)

private theorem symPowMatrix_degree_zero_entry {d : ℕ} (z : Matrix (Fin d) (Fin d) ℂ)
    (a b : Monomials (Fin d) 0) : symPowMatrix 0 z a b = 1 := by
  have hA := (Finsupp.degree_eq_zero_iff a.val).1 a.degree_eq
  have hB := (Finsupp.degree_eq_zero_iff b.val).1 b.degree_eq
  change (linSubst z (MvPolynomial.monomial b.val 1)).coeff a.val = 1
  rw [hA, hB, MvPolynomial.monomial_zero', map_one, map_one, AddMonoidAlgebra.coeff_one_zero]

/-- The omitted degree-zero places contribute exactly one. The
remaining factors have the same degree and can use the existing
homogeneous-exponent product compiler. -/
theorem exists_active_off_orbit_schur_symPow (q : D.X 0 ≃ Fin D.k) :
    let Active := {τ : Subtype S // τ.val ∈ D.aPlaces}
    ∃ A : WeylIndex (D.X 0) (fun τ : Subtype S ↦ D.columnCount τ) →
        Active → Monomials (Fin D.k) D.a,
      ∀ (z : Subtype S → Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ),
        schur (fun τ : Subtype S ↦ D.columnCount τ) z i j =
          ∏ τ : Active, symPowMatrix D.a ((z τ.val)ᵀ.submatrix q.symm q.symm) (A j τ) (A i τ) := by
  dsimp only
  let Active (τ : Subtype S) := τ.val ∈ D.aPlaces
  have h (τ : Subtype Active) := exists_schur_eq_symPowMatrix q
    (b := D.a) (τ := τ.val.val) (ite_eq_left τ.prop)
  choose ψ hψ using h
  refine ⟨fun i τ ↦ ψ τ (fun _ ↦ i τ.val), fun z i j ↦ ?_⟩
  let factor (τ : Subtype S) := schur (fun _ : Unit ↦ D.columnCount τ) (fun _ : Unit ↦ z τ)
    (fun _ : Unit ↦ i τ) (fun _ : Unit ↦ j τ)
  rw [schur_apply_eq_prod .refl]
  change ∏ τ : Subtype S, factor τ = _
  rw [← Fintype.prod_subtype_mul_prod_subtype Active factor]
  have inactive (τ : {τ : Subtype S // ¬ Active τ}) : factor τ.val = 1 := by
    obtain ⟨ξ, hξ⟩ := exists_schur_eq_symPowMatrix q (b := 0) (τ := τ.val.val)
      (ite_eq_right τ.prop)
    simpa only [factor, one_pow, one_mul, one_smul, symPowMatrix_degree_zero_entry] using
      hξ 1 (z τ.val) (fun _ ↦ i τ.val) (fun _ ↦ j τ.val)
  simp only [inactive, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [factor, one_pow, one_mul, one_smul] using
    hψ τ 1 (z τ.val) (fun _ ↦ i τ.val) (fun _ ↦ j τ.val)

end New.Columns

end
