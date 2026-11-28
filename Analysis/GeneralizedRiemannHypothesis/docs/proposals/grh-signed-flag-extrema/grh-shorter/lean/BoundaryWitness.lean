import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-! The extremizing two-plane block for the weighted principal-minor theorem.
The two diagonal entries may be arbitrary complex scalars. -/
namespace SignedFlagBoundary
open Matrix Complex
open scoped Matrix

noncomputable def H : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + I) / 2, (1 - I) / 2; (1 - I) / 2, (1 + I) / 2]

private lemma cq : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  simpa only [one_add_one_eq_two, map_one] using (map_add (starRingEnd ℂ) (1:ℂ) 1)

theorem unitary : Hᴴ * H = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose,
      Matrix.one_apply, star_def] <;> ring_nf <;> norm_num [cq]

theorem first_compression (a b : ℂ) :
    (Hᴴ * diagonal ![a,b] * H) 0 0 = (a+b) / 2 := by
  norm_num [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose, star_def,
    Matrix.diagonal]
  ring_nf
  norm_num [cq]
  ring

theorem signed_degenerate : (Hᴴ * diagonal ![(1 : ℂ),-1] * H) 0 0 = 0 := by
  rw [first_compression]
  norm_num

#print axioms unitary
#print axioms first_compression
#print axioms signed_degenerate
end SignedFlagBoundary
