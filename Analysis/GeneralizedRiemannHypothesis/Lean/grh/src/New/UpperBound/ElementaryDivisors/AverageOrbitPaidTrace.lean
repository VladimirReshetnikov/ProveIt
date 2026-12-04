import New.UpperBound.ElementaryDivisors.AverageOrbitTraceResidue

/-! The literal scalar quotient recovers the original trace modulo the
destination precision once its determinant product has been paid. -/

namespace New.Average

open Matrix MvPolynomial Module IsLocalRing

set_option autoImplicit false

private theorem prime_pow_dvd_nat_of_cast_dvd {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {p c y : ℕ} (hp : p.Prime) (hO : ¬ IsUnit (p : O)) (h : (p : O)^c ∣ (y : O)) : p^c ∣ y := by
  induction c generalizing y with
  | zero => simp
  | succ c ih =>
    have p_dvd_y : (p : O) ∣ (y : O) := (dvd_pow_self _ (by omega)).trans h
    have pd : p ∣ y := by
      by_contra hn
      have cop : IsCoprime (p : O) (y : O) := (hp.coprime_iff_not_dvd.mpr hn).cast
      exact hO (cop.isUnit_of_dvd p_dvd_y)
    obtain ⟨z, rfl⟩ := pd
    obtain ⟨a, ha⟩ := h
    rw [Nat.cast_mul, pow_succ', mul_assoc] at ha
    have hz : (p : O)^c ∣ (z : O) := ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) ha⟩
    rw [pow_succ']
    exact mul_dvd_mul_left p (ih hz)

/-- The quotient and modular inverse used by the scalar trace code also
recover the original source trace in the ambient ring. The input `Y` is
the actual natural numerator residue after reading the signed fold. -/
theorem paid_scalar_trace_dvd_sub {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {p D Y u v c X : ℕ} (hp : p.Prime) (hO : ¬ IsUnit (p : O)) (hD : D = p^v*u) (hcop : Nat.Coprime p u)
    (trace : O) (hpaid : (p : O)^(v+c) ∣ (Y : O) - (D : O)*trace)
    (hquot : (p : ℤ)^c ∣ (u : ℤ)*(X : ℤ) - ((Y / p^v : ℕ) : ℤ)) :
    (p : O)^c ∣ (X : O) - trace := by
  let P : O := (p : O)^v
  let Q : O := (p : O)^c
  let uO := (u : O)
  have hPN : P ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hDo : (D : O) = P*uO := by rw [hD, Nat.cast_mul, Nat.cast_pow]
  have hY : P ∣ (Y : O) := by
    have pq : (p : O)^(v+c) = P*Q := pow_add (p : O) v c
    have diff := (show P ∣ (p : O)^(v+c) by rw [pq]; exact dvd_mul_right _ _).trans hpaid
    have prod : P ∣ (D : O)*trace := by rw [hDo, mul_assoc]; exact dvd_mul_right _ _
    simpa only [sub_add_cancel] using dvd_add diff prod
  have dvdY := prime_pow_dvd_nat_of_cast_dvd hp hO hY
  have Yeq : (Y : O) = P*((Y / p^v : ℕ) : O) := by
    have hnat : Y = p^v * (Y / p^v) := by rw [mul_comm, Nat.div_mul_cancel dvdY]
    change (Y : O) = (p : O)^v * ((Y / p^v : ℕ) : O)
    exact_mod_cast hnat
  have divided : Q ∣ ((Y / p^v : ℕ) : O) - uO*trace := by
    obtain ⟨a, ha⟩ := hpaid
    rw [Yeq, hDo, pow_add, mul_assoc, ← mul_sub, mul_assoc] at ha
    exact ⟨a, mul_left_cancel₀ hPN ha⟩
  have read := map_dvd (Int.castRingHom O) hquot
  simp only [map_pow, map_sub, map_mul, map_natCast] at read
  change Q ∣ uO * (X : O) - ((Y / p^v : ℕ) : O) at read
  have hc : IsCoprime Q uO := by simpa only [Nat.cast_pow] using (hcop.pow_left c).cast (R := O)
  apply hc.dvd_of_dvd_mul_left
  have merged := dvd_add read divided
  simpa only [sub_add_sub_cancel, ← mul_sub] using merged

/-- The source trace modulo its destination precision is the program's
paid quotient. The two integer congruences read its actual selected
minor and signed numerator at the common working precision. -/
theorem padded_monomial_paid_trace_dvd_sub {k d n : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [CharZero O] (τ : Fin k → ℕ) (ι : W →+* O) (hW : d+k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (γ : Monomials (Fin k × Fin k) d)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d))
    (rows : Fin n → Fin d → Fin k) (cols : Fin n → (Fin d → Fin k) × Monomials (Fin k × Fin k) d)
    (hnonzero : (paddedOrbitMinor τ ρ t rows cols).det ≠ 0)
    (p uη vη f H w D Y u v c X : ℕ) (hp : p.Prime) (hO : ¬ IsUnit (p : O))
    (hvη : vη ≤ k*k*f) (hcopη : Nat.Coprime p uη) (hfacη : γ.val.multinomial = p^vη*uη)
    (hnative : (p : O)^(k*k*f) = (γ.val.multinomial : O) * η γ.val)
    (hη : (p : ℤ)^H ∣ (uη : ℤ)*(w : ℤ) - (p : ℤ)^(k*k*f-vη))
    (hD : D = p^v*u) (hcop : Nat.Coprime p u) (hprec : v+c ≤ H)
    (hden : (p : ℤ)^H ∣ (D : ℤ) - (paddedOrbitMinor τ ρ t rows cols).det)
    (hnum : (p : ℤ)^H ∣ (Y : ℤ) - (w : ℤ)*paddedMonomialTraceNumerator τ ρ t γ rows cols)
    (hquot : (p : ℤ)^c ∣ (u : ℤ)*(X : ℤ) - ((Y / p^v : ℕ) : ℤ)) :
    (p : O)^c ∣ (X : O) - largeWeightTrace τ ι hW ρ t η (monomial γ.val 1) := by
  let A := (paddedOrbitMinor τ ρ t rows cols).det
  let N := paddedMonomialTraceNumerator τ ρ t γ rows cols
  let T := largeWeightTrace τ ι hW ρ t η (monomial γ.val 1)
  have dRead : (p : O)^H ∣ (D : O) - (A : O) := by
    have h := map_dvd (Int.castRingHom O) hden
    simp only [map_pow, map_sub, map_natCast] at h
    exact h
  have nRead : (p : O)^H ∣ (Y : O) - (w : O)*(N : O) := by
    have h := map_dvd (Int.castRingHom O) hnum
    simp only [map_pow, map_sub, map_mul, map_natCast] at h
    exact h
  have weight := largeWeightTrace_mul_padded_minor_residue τ ι hW ρ t η γ b rows cols hnonzero
    p uη vη f H w hp.pos hvη hcopη hfacη hnative hη
  have congr : (p : O)^H ∣ (Y : O) - (D : O)*T := by
    have h := dvd_sub (dvd_add nRead weight) (dvd_mul_of_dvd_left dRead T)
    convert h using 1
    ring
  have paid : (p : O)^(v+c) ∣ (Y : O) - (D : O)*T := (pow_dvd_pow _ hprec).trans congr
  exact paid_scalar_trace_dvd_sub hp hO hD hcop T paid hquot

end New.Average
