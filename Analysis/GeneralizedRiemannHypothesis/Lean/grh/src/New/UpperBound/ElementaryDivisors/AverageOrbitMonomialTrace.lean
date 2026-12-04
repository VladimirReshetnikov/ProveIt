import New.UpperBound.ElementaryDivisors.AverageOrbitPrecisionSelection
import New.UpperBound.ElementaryDivisors.AverageOrbitTrace

/-! For a single monomial, the entire original selected trace numerator
is one native moment weight times a signed integer computed on the chosen orbit labels. -/

namespace New.Average

open Matrix MvPolynomial Module IsLocalRing

set_option autoImplicit false

/-- The projected composition of the unweighted monomial action and the
literal integer padded source orbit columns. -/
def paddedMonomialOrbitAction {k d n : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (γ : Monomials (Fin k × Fin k) d) (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ ∑ w : Fin d → Fin k, (tensorOrbitIncidence τ w γ (rows i) : ℤ) *
    (if t < ∑ l : Fin d, ρ ((cols j).1 l) then (tensorOrbitIncidence τ (cols j).1 (cols j).2 w : ℤ) else 0)

/-- The signed integer Cramer numerator before multiplication by the
original one-copy moment weight. -/
def paddedMonomialTraceNumerator {k d n : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (γ : Monomials (Fin k × Fin k) d) (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d) : ℤ :=
  let A := paddedOrbitMinor τ ρ t rows cols
  let C := paddedMonomialOrbitAction τ ρ t γ rows cols
  ∑ j : Fin n, (A.updateCol j (C.col j)).det

/-- The actual nonzero selected source minor clears the denominator of
the original monomial trace. The remaining numerator is the same
integer action minor, multiplied by its one-copy coefficient. -/
theorem largeWeightTrace_mul_padded_minor_monomial {k d n : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) (hW : d+k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (γ : Monomials (Fin k × Fin k) d)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d))
    (rows : Fin n → Fin d → Fin k) (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d)
    (hnonzero : (paddedOrbitMinor τ ρ t rows cols).det ≠ 0) :
    ((paddedOrbitMinor τ ρ t rows cols).det : O) * largeWeightTrace τ ι hW ρ t η (monomial γ.val 1) =
      η γ.val * (paddedMonomialTraceNumerator τ ρ t γ rows cols : O) := by
  let A := paddedOrbitMinor τ ρ t rows cols
  let C := paddedMonomialOrbitAction τ ρ t γ rows cols
  let f := Int.castRingHom O
  have selected (j : Fin n) : t < ∑ l : Fin d, ρ ((cols j).1 l) := by
    by_contra h
    exact hnonzero (padded_orbit_minor_zero_of_column τ ρ t rows cols j h)
  let J (j : Fin n) : {w : Fin d → Fin k // t < ∑ l : Fin d, ρ (w l)} × Monomials (Fin k × Fin k) d :=
    (⟨(cols j).1, selected j⟩, (cols j).2)
  have Aeq : A = tensorOrbitMinor τ ρ t rows J := by
    ext i j
    simp only [A, paddedOrbitMinor, tensorOrbitMinor, J, ite_eq_left (selected j)]
  let E : Matrix (Fin n) (Fin n) O := fun i j ↦
    (dualOperator τ η d (monomial γ.val 1) *ᵥ fun w ↦ (tensorOrbitIncidence τ (J j).1.val (J j).2 w : O)) (rows i)
  have action (j : Fin n) : E.col j = η γ.val • (C.map f).col j := by
    funext i
    change (∑ w : Fin d → Fin k, dualOperator τ η d (monomial γ.val 1) (rows i) w *
      (tensorOrbitIncidence τ (J j).1.val (J j).2 w : O)) = η γ.val * f (C i j)
    simp only [C, paddedMonomialOrbitAction, J, ite_eq_left (selected j), dualOperator_monomial_incidence,
      map_sum, map_mul, map_natCast, mul_assoc, Finset.mul_sum]
  have cramer := largeWeightTrace_mul_selected_orbit_minor_cramer τ ι hW ρ t η (monomial γ.val 1) b rows J
  change (∑ j : Fin n, (((tensorOrbitMinor τ ρ t rows J).map f).updateCol j (E.col j)).det) =
    ((tensorOrbitMinor τ ρ t rows J).map f).det * _ at cramer
  rw [← Aeq] at cramer
  change f A.det * _ = η γ.val * f (∑ j : Fin n, (A.updateCol j (C.col j)).det)
  rw [RingHom.map_det]
  change (A.map f).det * largeWeightTrace τ ι hW ρ t η (monomial γ.val 1) =
    η γ.val * f (∑ j : Fin n, (A.updateCol j (C.col j)).det)
  rw [← cramer, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [action j, Matrix.det_updateCol_smul, RingHom.map_det]
  change η γ.val * ((A.map f).updateCol j ((C.map f).col j)).det = η γ.val * ((A.updateCol j (C.col j)).map f).det
  rw [Matrix.map_updateCol]
  rfl

end New.Average
