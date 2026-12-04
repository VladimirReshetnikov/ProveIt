import New.UpperBound.ElementaryDivisors.AverageOrbitSelection

/-! At a single finite precision, the actual source basis dimension is
the largest nonzero minor size of the generated orbit table. -/

namespace New.Average

open Matrix Module

set_option autoImplicit false

/-- The raw generated table retains all tensor words and fills a column
with zero when its source root weight fails the cutoff. -/
def paddedOrbitMinor {k d m : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (rows : Fin m → Fin d → Fin k) (cols : Fin m → (Fin d → Fin k) × Monomials (Fin k × Fin k) d) :
    Matrix (Fin m) (Fin m) ℤ := fun i j ↦
  if t < ∑ l : Fin d, ρ ((cols j).1 l) then (tensorOrbitIncidence τ (cols j).1 (cols j).2 (rows i) : ℤ) else 0

/-- A padded minor with an ineligible column vanishes exactly. -/
theorem padded_orbit_minor_zero_of_column {k d m : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (rows : Fin m → Fin d → Fin k) (cols : Fin m → (Fin d → Fin k) × Monomials (Fin k × Fin k) d)
    (j : Fin m) (hj : ¬ t < ∑ l : Fin d, ρ ((cols j).1 l)) :
    (paddedOrbitMinor τ ρ t rows cols).det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have zeroEntry : paddedOrbitMinor τ ρ t rows cols (σ j) j = 0 := by simp [paddedOrbitMinor, hj]
  have zeroProd : (∏ i : Fin m, paddedOrbitMinor τ ρ t rows cols (σ i) i) = 0 :=
    Finset.prod_eq_zero (f := fun i : Fin m ↦ paddedOrbitMinor τ ρ t rows cols (σ i) i) (Finset.mem_univ j) zeroEntry
  rw [zeroProd, mul_zero]

/-- A single finite modulus finds the exact largest nonzero minor size
on the actual padded table. `B` bounds the source basis dimension and
`B! + 1` pays the possible determinant valuation. -/
theorem padded_orbit_maximal_size_at_precision {k d n p : ℕ} {O : Type}
    [CommRing O] [IsDomain O] [CharZero O] (hp : p.Prime) (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) (B H : ℕ) (hB : n ≤ B) (hH : B.factorial+1 ≤ H) :
    (∃ (rows : Fin n → Fin d → Fin k) (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d),
      ¬ (p : ℤ) ^ H ∣ (paddedOrbitMinor τ ρ t rows cols).det) ∧
    ∀ (m : ℕ) (_ : n < m) (rows : Fin m → Fin d → Fin k)
      (cols : Fin m → (Fin d → Fin k) × Monomials (Fin k × Fin k) d),
      (p : ℤ) ^ H ∣ (paddedOrbitMinor τ ρ t rows cols).det := by
  constructor
  · obtain ⟨rows, cols, hcols⟩ := exists_full_source_orbit_minor τ ρ t b
    let cols' (j : Fin n) := ((cols j).1.val, (cols j).2)
    have same : paddedOrbitMinor τ ρ t rows cols' = tensorOrbitMinor τ ρ t rows cols := by
      ext i j
      simp [paddedOrbitMinor, tensorOrbitMinor, cols', (cols j).1.property]
    refine ⟨rows, cols', fun hbig ↦ ?_⟩
    rw [same] at hbig
    have hN : n.factorial+1 ≤ H := (Nat.succ_le_succ (Nat.factorial_le hB)).trans hH
    exact tensor_orbit_minor_not_divisible_at_precision hp τ ρ t rows cols hcols
      ((pow_dvd_pow (p : ℤ) hN).trans hbig)
  · intro m hm rows cols
    have hzero : (paddedOrbitMinor τ ρ t rows cols).det = 0 := by
      by_cases good : ∀ j : Fin m, t < ∑ l : Fin d, ρ ((cols j).1 l)
      · let cols' (j : Fin m) : {w : Fin d → Fin k // t < ∑ l : Fin d, ρ (w l)} ×
            Monomials (Fin k × Fin k) d := (⟨(cols j).1, good j⟩, (cols j).2)
        have same : paddedOrbitMinor τ ρ t rows cols = tensorOrbitMinor τ ρ t rows cols' := by
          ext i j
          simp [paddedOrbitMinor, tensorOrbitMinor, cols', good j]
        rw [same]
        exact source_orbit_minor_det_zero_above_dimension τ ρ t b hm rows cols'
      · obtain ⟨j, hj⟩ := not_forall.mp good
        exact padded_orbit_minor_zero_of_column τ ρ t rows cols j hj
    rw [hzero]
    exact dvd_zero _

/-- At the literal ambient horizon `k^d` and its factorial working
precision, the original source basis dimension is the largest order of
a surviving minor. No supplied dimension bound is required. -/
theorem padded_orbit_maximal_size_at_ambient_precision {k d n p : ℕ} {O : Type}
    [CommRing O] [IsDomain O] [CharZero O] (hp : p.Prime) (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) (c : ℕ) :
    let H := c + ((k^d).factorial + 1)
    (∃ (rows : Fin n → Fin d → Fin k) (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d),
      ¬ (p : ℤ) ^ H ∣ (paddedOrbitMinor τ ρ t rows cols).det) ∧
    ∀ (m : ℕ) (_ : n < m) (rows : Fin m → Fin d → Fin k)
      (cols : Fin m → (Fin d → Fin k) × Monomials (Fin k × Fin k) d),
      (p : ℤ) ^ H ∣ (paddedOrbitMinor τ ρ t rows cols).det := by
  intro H
  obtain ⟨rows, cols, nonzero⟩ := exists_full_source_orbit_minor τ ρ t b
  have injective : Function.Injective rows := by
    intro i j eq
    by_contra ne
    apply nonzero
    exact Matrix.det_zero_of_row_eq ne (by funext l; simp only [tensorOrbitMinor, eq])
  have bound : n ≤ k^d := by
    simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective rows injective
  exact padded_orbit_maximal_size_at_precision hp τ ρ t b (k^d) H bound (by dsimp [H]; omega)

end New.Average
