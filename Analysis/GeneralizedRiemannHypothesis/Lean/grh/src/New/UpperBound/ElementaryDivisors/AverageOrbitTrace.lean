import New.UpperBound.ElementaryDivisors.AverageOrbitMinorBound

/-! Recover the original restricted trace from the same selected integral
orbit columns, with the selected determinant as its denominator. -/

namespace New.Average

open Matrix MvPolynomial LinearMap Submodule Module IsLocalRing

set_option autoImplicit false

private theorem trace_adjugate_correspondence {n : ℕ} {O : Type} [CommRing O]
    (R B F : Matrix (Fin n) (Fin n) O) :
    ((R*B).adjugate * (R*F*B)).trace = (R*B).det * F.trace := by
  have inner : (R*B).adjugate * (R*F*B) = R.det • (B.adjugate*F*B) := by
    calc
      _ = B.adjugate * (R.adjugate*R) * F * B := by simp only [adjugate_mul_distrib, Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
  have cycle : (B.adjugate*F*B).trace = ((B*B.adjugate)*F).trace :=
    (trace_mul_comm (B.adjugate*F) B).trans (congrArg Matrix.trace (Matrix.mul_assoc B B.adjugate F).symm)
  rw [inner, trace_smul, cycle, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, trace_smul, det_mul]
  simp only [smul_eq_mul, mul_assoc]

/-- For selected source rows and orbit columns of the actual basis size,
the corresponding minor's determinant times `largeWeightTrace` is the
trace of a literal adjugate product. The right-hand trace uses only the
original orbit columns and the original dual Schur operator. -/
theorem largeWeightTrace_mul_selected_orbit_minor {k d n : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) (hW : d+k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d))
    (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d) :
    let A : Matrix (Fin n) (Fin n) O := (tensorOrbitMinor τ ρ t rows cols).map (Int.castRingHom O)
    let C : Matrix (Fin n) (Fin n) O := fun i j ↦
      (dualOperator τ η d ψ *ᵥ fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O)) (rows i)
    (A.adjugate * C).trace = A.det * largeWeightTrace τ ι hW ρ t η ψ := by
  intro A C
  let U := largeWeightSubmodule O τ ρ t d
  let X (j : Fin n) : U :=
    ⟨fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O), by
      change (fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O)) ∈ largeWeightSubmodule O τ ρ t d
      rw [largeWeightSubmodule_eq_span_incidence]
      exact subset_span ⟨cols j, rfl⟩⟩
  let F := largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ)
  let R : Matrix (Fin n) (Fin n) O := fun i j ↦ (b j).val (rows i)
  let B : Matrix (Fin n) (Fin n) O := fun i j ↦ b.repr (X j) i
  let E := LinearMap.toMatrix b b F
  have eval_coords (u : U) (i : Fin n) : ∑ j, R i j * b.repr u j = u.val (rows i) := by
    have h : (∑ j, b.repr u j • b j : U) = u := b.sum_repr u
    have e := congrArg (fun x : U ↦ x.val (rows i)) h
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R,
      mul_comm] using e
  have hA : R*B = A := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ l, R i l * b.repr (X j) l) = (↑(↑(tensorOrbitIncidence τ (cols j).1.val (cols j).2 (rows i)) : ℤ) : O)
    rw [Int.cast_natCast]
    exact eval_coords (X j) i
  have applied (i j : Fin n) : (E*B) i j = b.repr (F (X j)) i := by
    rw [Matrix.mul_apply]
    exact congrFun (LinearMap.toMatrix_mulVec_repr b b F (X j)) i
  have hC : R*E*B = C := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [applied]
    rw [eval_coords]
    simp only [C, F, coe_largeWeightRep_apply, ← dualOperator_apply, X]
  have hTrace : E.trace = largeWeightTrace τ ι hW ρ t η ψ := by
    rw [largeWeightTrace_apply, trace_eq_matrix_trace O b]
  simpa only [hA, hC, hTrace] using trace_adjugate_correspondence R B E

/-- The denominator-cleared source trace can be computed by ordinary
selected determinants, each replacing one column by the corresponding
actual dual Schur action. No separate adjugate evaluation is needed. -/
theorem largeWeightTrace_mul_selected_orbit_minor_cramer {k d n : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) (hW : d+k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d))
    (rows : Fin n → Fin d → Fin k)
    (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d) :
    let A : Matrix (Fin n) (Fin n) O := (tensorOrbitMinor τ ρ t rows cols).map (Int.castRingHom O)
    let C : Matrix (Fin n) (Fin n) O := fun i j ↦
      (dualOperator τ η d ψ *ᵥ fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O)) (rows i)
    (∑ j : Fin n, (A.updateCol j (C.col j)).det) = A.det * largeWeightTrace τ ι hW ρ t η ψ := by
  intro A C
  have h := largeWeightTrace_mul_selected_orbit_minor τ ι hW ρ t η ψ b rows cols
  change (A.adjugate*C).trace = A.det * largeWeightTrace τ ι hW ρ t η ψ at h
  refine Eq.trans ?_ h
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (A.updateCol j (C.col j)).det = (A.adjugate *ᵥ C.col j) j
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]

end New.Average
