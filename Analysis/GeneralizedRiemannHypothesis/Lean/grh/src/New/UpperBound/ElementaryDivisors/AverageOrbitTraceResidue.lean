import New.UpperBound.ElementaryDivisors.AverageOrbitMonomialTrace

/-! Transfer the computed one-copy moment residue to the original source
coefficient without dividing by a nonunit in the finite quotient. -/

namespace New.Average

open Matrix MvPolynomial Module IsLocalRing

set_option autoImplicit false

private theorem moment_weight_dvd_sub {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {p u v a H w : ℕ} (hp : 0 < p) (hv : v ≤ a) (hcop : Nat.Coprime p u) (η : O)
    (hnative : η * ((p^v*u : ℕ) : O) = (p : O)^a)
    (hresidue : (p : ℤ)^H ∣ (u : ℤ)*(w : ℤ) - (p : ℤ)^(a-v)) :
    (p : O)^H ∣ (w : O) - η := by
  have hne : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hcofactor : (u : O) * η = (p : O)^(a-v) := by
    apply mul_left_cancel₀ (pow_ne_zero v hne)
    rw [← pow_add, Nat.add_sub_of_le hv]
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_left_comm, mul_comm (η : O), mul_assoc] using hnative
  have hc : IsCoprime ((p : O)^H) (u : O) := by
    simpa only [Nat.cast_pow] using (hcop.pow_left H).cast (R := O)
  apply hc.dvd_of_dvd_mul_left
  have hm := map_dvd (Int.castRingHom O) hresidue
  simp only [map_pow, map_sub, map_mul, map_natCast] at hm
  simpa only [mul_sub, hcofactor] using hm

/-- At the literal selected source minor, the original trace times its
integer determinant has the residue given by the generated moment
weight and the same signed numerator. The supplied residue is the
prime-free cofactor equation computed by the object package. -/
theorem largeWeightTrace_mul_padded_minor_residue {k d n : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [CharZero O] (τ : Fin k → ℕ) (ι : W →+* O) (hW : d+k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (γ : Monomials (Fin k × Fin k) d)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d))
    (rows : Fin n → Fin d → Fin k) (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d)
    (hnonzero : (paddedOrbitMinor τ ρ t rows cols).det ≠ 0)
    (p u v f H w : ℕ) (hp : 0 < p) (hv : v ≤ k*k*f) (hcop : Nat.Coprime p u)
    (hfac : γ.val.multinomial = p^v*u)
    (hnative : (p : O)^(k*k*f) = (γ.val.multinomial : O) * η γ.val)
    (hresidue : (p : ℤ)^H ∣ (u : ℤ)*(w : ℤ) - (p : ℤ)^(k*k*f-v)) :
    (p : O)^H ∣ (w : O) * (paddedMonomialTraceNumerator τ ρ t γ rows cols : O) -
      ((paddedOrbitMinor τ ρ t rows cols).det : O) * largeWeightTrace τ ι hW ρ t η (monomial γ.val 1) := by
  have hη : η γ.val * ((p^v*u : ℕ) : O) = (p : O)^(k*k*f) := by
    simpa only [hfac, mul_comm] using hnative.symm
  rw [largeWeightTrace_mul_padded_minor_monomial τ ι hW ρ t η γ b rows cols hnonzero, ← sub_mul]
  exact dvd_mul_of_dvd_left (moment_weight_dvd_sub hp hv hcop (η γ.val) hη hresidue) _

end New.Average
