import New.UpperBound.ElementaryDivisors.AverageOrbitIncidence

/-! A finite precision bound for the original integer orbit matrices. -/

namespace New.Average

open Matrix Finset

/-- A selected minor of the original generating table, using the actual
high-weight tensor columns and original monomial labels. -/
def tensorOrbitMinor {k d n : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 (rows i) : ℤ)

/-- The literal selected incidence minor has integer magnitude at most
`n!`, uniformly in the source block weights and tensor degree. -/
theorem tensor_orbit_minor_abs_le_factorial {k d n : ℕ} (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d) :
    (tensorOrbitMinor τ ρ t rows cols).det.natAbs ≤ n.factorial := by
  let G := tensorOrbitMinor τ ρ t rows cols
  have hEntry (i j : Fin n) : |G i j| ≤ (1 : ℤ) := by
    simp only [G, tensorOrbitMinor, tensorOrbitIncidence]
    split <;> simp
  have hAbs : |G.det| ≤ (n.factorial : ℤ) := by
    rw [Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i|) ≤
          ∑ _ : Equiv.Perm (Fin n), (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (fun (i : Fin n) _ ↦ abs_nonneg (G (σ i) i)) (fun i _ ↦ hEntry (σ i) i)
      _ = (n.factorial : ℤ) := by simp [Fintype.card_perm]
  rw [Int.abs_eq_natAbs] at hAbs
  exact_mod_cast hAbs

/-- A nonzero source orbit minor stays nonzero at a precision depending
only on its size. This gives a finite search horizon before choosing a
basis for the large-weight submodule. -/
theorem tensor_orbit_minor_not_divisible_at_precision {k d n p : ℕ} (hp : p.Prime)
    (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d)
    (hd : (tensorOrbitMinor τ ρ t rows cols).det ≠ 0) :
    ¬ (p : ℤ) ^ (n.factorial+1) ∣ (tensorOrbitMinor τ ρ t rows cols).det := by
  let D := (tensorOrbitMinor τ ρ t rows cols).det
  intro hpD
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hpD
  have hge := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hpD
  have bound := tensor_orbit_minor_abs_le_factorial τ ρ t rows cols
  have hlt : n.factorial < p ^ (n.factorial+1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  exact hlt.not_ge (hge.trans bound)

end New.Average
