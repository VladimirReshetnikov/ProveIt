import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic core of the orthogonal-projector disc witness

Component validation for the proposed simplification of RealPlaceGauge.
This file proves the finite matrix identities; it does not import or certify
the GRH project, construct its common-kernel projector, or prove Gaussian
integration. `sqNorm` is the sum of coordinate squared absolute values, hence
the squared Euclidean norm (not the sup norm on the function space).

Validated against Lean 4.35.0 and mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679.
-/

namespace GRHSimplification

open Matrix Complex

variable {ι κ : Type*} [Fintype ι]

/-- Squared Euclidean length, expressed without an auxiliary `PiLp` coercion. -/
noncomputable def sqNorm (u : ι → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

theorem sqNorm_nonneg (u : ι → ℂ) : 0 ≤ sqNorm u :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (u i)

theorem star_dot_self (u : ι → ℂ) : star u ⬝ᵥ u = (sqNorm u : ℂ) := by
  simp [sqNorm, dotProduct, Complex.normSq_eq_conj_mul_self]

theorem sqNorm_smul (a : ℂ) (u : ι → ℂ) :
    sqNorm (a • u) = Complex.normSq a * sqNorm u := by
  simp [sqNorm, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- For a self-adjoint idempotent, pairing with its image gives its image's
squared norm. This fixes the complex conjugation convention in the witness. -/
theorem projection_pairing (P : Matrix ι ι ℂ) (hH : Pᴴ = P)
    (hP : P * P = P) (u : ι → ℂ) :
    star u ⬝ᵥ (P *ᵥ u) = star (P *ᵥ u) ⬝ᵥ (P *ᵥ u) := by
  symm
  calc
    star (P *ᵥ u) ⬝ᵥ (P *ᵥ u)
        = star u ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ u)) := by
          rw [star_mulVec]
          exact (dotProduct_mulVec (star u) Pᴴ (P *ᵥ u)).symm
    _ = star u ⬝ᵥ (P *ᵥ u) := by rw [hH, mulVec_mulVec, hP]

/-- The vector realizing the scalar `z` by pairing with `u`. -/
noncomputable def projectionWitness (P : Matrix ι ι ℂ) (u : ι → ℂ) (z : ℂ) : ι → ℂ :=
  (z / (sqNorm (P *ᵥ u) : ℂ)) • (P *ᵥ u)

/-- The witness stays in every linear constraint annihilating the projector. -/
theorem projectionWitness_constraints (C : Matrix κ ι ℂ) (P : Matrix ι ι ℂ)
    (hC : C * P = 0) (u : ι → ℂ) (z : ℂ) :
    C *ᵥ projectionWitness P u z = 0 := by
  simp [projectionWitness, mulVec_smul, mulVec_mulVec, hC]

/-- When the projected vector is nonzero, the witness has exactly the prescribed
pairing. Positivity avoids all use of totalized division at zero. -/
theorem projectionWitness_pairing (P : Matrix ι ι ℂ) (hH : Pᴴ = P)
    (hP : P * P = P) (u : ι → ℂ) (z : ℂ) (hq : 0 < sqNorm (P *ᵥ u)) :
    star u ⬝ᵥ projectionWitness P u z = z := by
  rw [projectionWitness, dotProduct_smul, projection_pairing P hH hP, star_dot_self]
  simp [smul_eq_mul, Complex.ofReal_ne_zero.mpr hq.ne']

/-- Its squared Euclidean norm is `|z|²/q`, with `q=|Pu|²`. -/
theorem projectionWitness_sqNorm (P : Matrix ι ι ℂ) (u : ι → ℂ) (z : ℂ)
    (hq : 0 < sqNorm (P *ᵥ u)) :
    sqNorm (projectionWitness P u z) = ‖z‖ ^ 2 / sqNorm (P *ᵥ u) := by
  rw [projectionWitness, sqNorm_smul, Complex.normSq_div, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq]
  field_simp [hq.ne']

end GRHSimplification

#print axioms GRHSimplification.projection_pairing
#print axioms GRHSimplification.projectionWitness_constraints
#print axioms GRHSimplification.projectionWitness_pairing
#print axioms GRHSimplification.projectionWitness_sqNorm
