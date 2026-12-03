import New.UpperBound.Kernels.ProjectiveLiftGauge

/-!
# Magnitude of a sample determinant in original vacuum normalization

The determinant of the original matrix is the projective numerator
determinant multiplied by the same restoration scalar to the matrix
size. This gives bounds for the original marked complex and local
magnitudes in terms of the actual projective matrix.
-/

noncomputable section

namespace New.Parameters

open Space NumberField

variable {P : Parameters} {s : ℕ} {m n : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)

/-- The finite matrix of vacuum sample numerators with one chosen
anchor and integer denominator. -/
def projectiveVacuumSampleMatrix (x : m → m → n → 𝔸f (P.E s))
    (u : n → 𝔸f (P.E s)) (d : ℤ) : Matrix m m ℂ :=
  Matrix.of fun i j => (d : ℂ) * (intVacuum V (finVec (x i j)) / intVacuum V (finVec u))

/-- The original determinant is recovered by the exact source scalar
to the full matrix size. -/
theorem det_intVacuum_samples_eq_restore (x : m → m → n → 𝔸f (P.E s))
    (u : n → 𝔸f (P.E s)) (hu : V.vacElem (finVec u) ≠ 0) {d : ℤ} (hd : d ≠ 0) :
    (Matrix.of fun i j => intVacuum V (finVec (x i j))).det =
      projectiveVacuumRestore V u d ^ Fintype.card m * (projectiveVacuumSampleMatrix V x u d).det := by
  have hAnchor := intVacuum_anchor_ne_zero V u hu
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [← Matrix.det_smul]
  congr 1
  ext i j
  change intVacuum V (finVec (x i j)) =
    (intVacuum V (finVec u) / (d : ℂ)) *
      ((d : ℂ) * (intVacuum V (finVec (x i j)) / intVacuum V (finVec u)))
  field_simp

/-- Every complex conjugate of the original determinant satisfies the
projective bound with the literal original archimedean cap restored. -/
theorem norm_det_intVacuum_samples_le_projective [V.IsStd]
    (x : m → m → n → 𝔸f (P.E s)) (u : n → 𝔸f (P.E s))
    (hu : V.vacElem (finVec u) ≠ 0) {d : ℤ} (hd : d ≠ 0) (σ : ℂ ≃+* ℂ) :
    ‖σ (Matrix.of fun i j => intVacuum V (finVec (x i j))).det‖ ≤
      (Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ Fintype.card n / d.natAbs) ^ Fintype.card m *
        ‖σ (projectiveVacuumSampleMatrix V x u d).det‖ := by
  rw [det_intVacuum_samples_eq_restore V x u hu hd, map_mul, norm_mul, map_pow, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projectiveVacuumRestore_le V u d σ) _) (norm_nonneg _)

/-- For an unweighted projective determinant the extra local factor
is at most the prime power from the integer denominator, raised to
the matrix size. -/
theorem norm_iota_det_intVacuum_samples_le_projective [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (x : m → m → n → 𝔸f (P.E s)) (u : n → 𝔸f (P.E s))
    (hu : V.vacElem (finVec u) ≠ 0) {d : ℤ} (hd : d ≠ 0) :
    ‖ιₚ (Matrix.of fun i j => intVacuum V (finVec (x i j))).det‖ ≤
      (p : ℝ) ^ (padicValNat p d.natAbs * Fintype.card m) *
        ‖ιₚ (projectiveVacuumSampleMatrix V x u d).det‖ := by
  rw [det_intVacuum_samples_eq_restore V x u hu hd, map_mul, norm_mul, map_pow, norm_pow, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projectiveVacuumRestore_le_primePower V u hd) _)
    (norm_nonneg _)

end New.Parameters
