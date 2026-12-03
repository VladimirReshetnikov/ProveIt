import New.Derivatives.Vacuum.RankOneVacuumFourierReadback
import New.Derivatives.Vacuum.FiniteVacuumTorsionField

/-!
# Denominators in the original rank-one Fourier witness

The Fourier representatives lie in the vacuum lattice or its inverse
under multiplication by `q₁`. The original idele bounds give common
denominators for the torsion factors and for the additive phases at
bounded rational samples.
-/

noncomputable section

namespace New.Parameters

open NumberField Space stdLattice

variable (P : Parameters) (s : ℕ)

/-- Multiplication by a natural number on a rational sample agrees
with scaling its finite adelic coordinate. -/
theorem rankOneFiniteImage_nat_mul (N : ℕ) (ξ : P.E s) :
    P.rankOneFiniteImage s ((N : P.E s) * ξ) = (N : 𝔸f (P.E s)) * P.rankOneFiniteImage s ξ := by
  unfold rankOneFiniteImage
  change finiteImage ((N : P.E s) • (fun _ : Unit => ξ)) () = _
  rw [map_smul]
  simp [Pi.smul_apply, Algebra.smul_def]

theorem rankOneFiniteImage_eq_inv_alpha_mul (ξ : P.E s) :
    P.rankOneFiniteImage s ξ = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) ξ :=
  finiteImage_id_eq_inv_alpha_mul ξ

/-- The raw finite coordinate of an integer is integral because the
inverse of the original source idele is integral. -/
theorem rankOneFiniteImage_mem_of_isIntegral (ξ : P.E s) (hξ : IsIntegral ℤ ξ) :
    P.rankOneFiniteImage s ξ ∈ Ô (P.E s) := by
  rw [P.rankOneFiniteImage_eq_inv_alpha_mul]
  exact mul_mem (inv_alpha_mem (P := P) (s := s)) (algebraMap_mem_Ô.mpr hξ)

/-- A rank-one coordinate in the original vacuum lattice has
arithmetic denominator at most `q₁`. -/
theorem isIntegral_q_mul_of_rankOne_mem_idealLattice (ξ : P.E s)
    (hξ : (fun _ : Unit => ξ) ∈ idealLattice (P.E s) Unit) :
    IsIntegral ℤ ((P.q₁ s : P.E s) * ξ) := by
  have h' : P.rankOneFiniteImage s ξ ∈ Ô (P.E s) :=
    (mem_stdLattice.mp (mem_idealLattice.mp hξ)) ()
  have hCancel : (P.α s).val * (P.α s)⁻¹.val = 1 := by simp [← Units.val_mul]
  apply algebraMap_mem_Ô.mp
  rw [map_mul, map_natCast]
  rw [P.rankOneFiniteImage_eq_inv_alpha_mul] at h'
  have hInt := mul_mem (q₁_mul_alpha_mem (P := P) (s := s)) h'
  rw [mul_assoc, ← mul_assoc (P.α s).val, hCancel, one_mul] at hInt
  exact hInt

variable {P s} {Γ : Type} [Fintype Γ] {c : ℂ}

/-- At any rational sample with denominator `M`, the actual Fourier
phase has order dividing `2*(M*q₁)^2`. -/
theorem RankOneVacuumFourierWitness.phase_pow_eq_one
    (W : P.RankOneVacuumFourierWitness s Γ c) (M : ℕ) (ξ : P.E s)
    (hξ : IsIntegral ℤ ((M : P.E s) * ξ)) (j : Γ) :
    selfDualAddChar (P.E s) (rankOneFourierPhaseArgument
      (P.rankOneFiniteImage s (W.gamma j)) (P.rankOneFiniteImage s W.shift)
      (P.rankOneFiniteImage s ξ)) ^ (2 * (M * P.q₁ s)^2) = 1 := by
  apply rankOneFourierPhase_pow_eq_one
  · exact mul_mem (natCast_mem (Ô (P.E s)) _) ((mem_stdLattice.mp (mem_idealLattice.mp (W.gamma_mem j))) ())
  · rw [Nat.cast_mul, mul_assoc, ← P.rankOneFiniteImage_nat_mul]
    exact mul_mem (natCast_mem (Ô (P.E s)) _) ((mem_stdLattice.mp (mem_idealLattice.mp W.q_mul_shift_mem)) ())
  · rw [Nat.mul_comm M, Nat.cast_mul, mul_assoc, ← P.rankOneFiniteImage_nat_mul]
    exact mul_mem (natCast_mem (Ô (P.E s)) _) (P.rankOneFiniteImage_mem_of_isIntegral s _ hξ)

set_option maxHeartbeats 800000 in
/-- The literal rational theta-product argument has denominator
`M*q₁^2` before taking the trace coordinate. -/
theorem RankOneVacuumFourierWitness.isIntegral_mul_rational_shift
    (W : P.RankOneVacuumFourierWitness s Γ c) (M : ℕ) (ξ : P.E s)
    (hξ : IsIntegral ℤ ((M : P.E s) * ξ)) (j : Γ) :
    IsIntegral ℤ (((M * P.q₁ s ^ 2 : ℕ) : P.E s) * (ξ + (W.gamma j + W.shift))) := by
  let q := (P.q₁ s : P.E s)
  have hγ := P.isIntegral_q_mul_of_rankOne_mem_idealLattice s _ (W.gamma_mem j)
  have hb := P.isIntegral_q_mul_of_rankOne_mem_idealLattice s _ W.q_mul_shift_mem
  rw [Nat.cast_mul, Nat.cast_pow]
  change IsIntegral ℤ ((M : P.E s) * q^2 * (ξ + (W.gamma j + W.shift)))
  have hEq : (M : P.E s) * q^2 * (ξ + (W.gamma j + W.shift)) =
      q^2 * ((M : P.E s) * ξ) +
        ((M : P.E s) * q * (q * W.gamma j) + (M : P.E s) * (q * (q * W.shift))) := by ring
  rw [hEq]
  have hq : IsIntegral ℤ q := isIntegral_natCast (P.q₁ s)
  have hM : IsIntegral ℤ (M : P.E s) := isIntegral_natCast M
  exact ((hq.pow 2).mul hξ).add ((((hM.mul hq).mul hγ)).add (hM.mul hb))

/-- The trace denominator for every source theta factor in the Fourier
sum is `M*q₁^3`. -/
theorem RankOneVacuumFourierWitness.mul_zetaCoord_mem_quadInt
    (W : P.RankOneVacuumFourierWitness s Γ c) (M : ℕ) (ξ : P.E s)
    (hξ : IsIntegral ℤ ((M : P.E s) * ξ)) (j : Γ) (k : Fin (P.q₁ s)) :
    ((M * P.q₁ s ^ 3 : ℕ) : ℂ) *
      (P.zetaCoord s k (ξ + (W.gamma j + W.shift)) : ℂ) ∈ quadInt P.d := by
  have hζ : IsIntegral ℤ (star (P.ζ s ^ k.val)) := by
    have hp := (star (P.zetaInt s ^ k.val)).isIntegral_coe
    change IsIntegral ℤ ((star (P.zetaInt s ^ k.val) : 𝓞 (P.E s)) : P.E s) at hp
    simpa only [coe_star_ringOfIntegers, map_pow, coe_zetaInt] using hp
  have h := (W.isIntegral_mul_rational_shift M ξ hξ j).mul hζ
  rw [mul_assoc] at h
  have hN : M * P.q₁ s ^ 3 = (M * P.q₁ s ^ 2) * P.q₁ s := by rw [pow_succ, mul_assoc]
  rw [hN]
  exact mul_vacuumFrameTorsionCoordinate_mem_quadInt (P := P) (s := s)
    (P.q₁ s) (M * P.q₁ s ^ 2) (NeZero.pos _) _ _ h

end New.Parameters

end
