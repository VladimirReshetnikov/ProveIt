import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! Determinant normalization for the rank-one spherical resolvent.
The row and column use a one-dimensional auxiliary index type. -/
open Matrix
namespace SphericalDefect

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

theorem determinantRatio
    (U : Matrix n n F) (x : Matrix n Unit F) (L : Matrix Unit n F)
    (z d : F) (normalize : L * x = 1)
    (h : IsUnit ((z • (1 : Matrix n n F) - U).det)) :
    let A := z • (1 : Matrix n n F) - U
    let C := U - d • (x * L * U)
    (z • (1 : Matrix n n F) - C).det =
      A.det * (1 - d + d * z * (L * A⁻¹ * x) () ()) := by
  intro A C
  have inv : U * A⁻¹ = z • A⁻¹ - 1 := by
    have h1 : A * A⁻¹ = 1 := mul_nonsing_inv A h
    simpa [A, sub_mul, Matrix.smul_mul, sub_eq_iff_eq_add, eq_sub_iff_add_eq,
      add_comm] using congrArg (fun t => z • A⁻¹ - t) h1
  have hfact : z • (1 : Matrix n n F) - C = A + x * (d • (L * U)) := by
    simp [A, C, Matrix.mul_smul, Matrix.mul_assoc, add_comm,
      add_assoc, sub_eq_add_neg]
  have row : d • (L * U) * A⁻¹ * x = (d * z) • (L * A⁻¹ * x) - d • (1 : Matrix Unit Unit F) := by
    simp [Matrix.smul_mul, Matrix.mul_assoc, inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, normalize, smul_sub, smul_smul]
  rw [hfact, Matrix.det_add_mul x (d • (L * U)) h, row, Matrix.det_unique (n := Unit)]
  simp [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_comm, add_assoc, sub_eq_add_neg]
  left
  ring

end SphericalDefect
#print axioms SphericalDefect.determinantRatio
