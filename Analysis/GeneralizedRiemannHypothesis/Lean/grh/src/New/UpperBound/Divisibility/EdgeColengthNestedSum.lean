import New.UpperBound.Divisibility.EdgeColengthSelectedMinor

/-!
# The original edge coefficients as two finite contractions

Expanding the actual depth diagonal fixes the contraction index and
the orientation of both letter matrices. The outer origin condition
and the original transition coefficient are unchanged.
-/

noncomputable section

namespace New.FrobeniusCycle

open Matrix
open scoped BigOperators

variable {N k r : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype (ParahoricCosets W k r)]

/-- The exact edge entry uses the origin mask and the transition
coefficient, with the depth and two letter slices contracted in their
original order. -/
theorem edgeHeckeMatrix_apply_depth_sum (T : FrobeniusCycle N W O) (n : ℕ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (x y : X) (i j : I) :
    T.edgeHeckeMatrix n J 𝓔 (x,i) (y,j) =
      ∑ b : ParahoricCosets W k r, if 𝓔.origin (x,b) = y then
        𝓔.transition (x,b) (J i).2 (J j).2 *
          (∑ t : Exponents N k n, (T.p : O)^T.depth k n r t *
            ((T.letterRep n (𝓔.originBasisChange (x,b))) (J j).1 t *
              (T.letterRep n (𝓔.terminusBasisChange b)) t (J i).1))
      else 0 := by
  rw [T.edgeHeckeMatrix_apply]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> try rfl
  congr 1
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [FrobeniusCycle.depthPower, Matrix.mul_diagonal]
  ac_rfl

end New.FrobeniusCycle

end
