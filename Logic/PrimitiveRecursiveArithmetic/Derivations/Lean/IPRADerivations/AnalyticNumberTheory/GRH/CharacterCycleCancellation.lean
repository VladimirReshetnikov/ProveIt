import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# An error bound for an approximately rotated character cycle

The original and translated residue sums agree after reindexing. A
bound on each actual translated entry's difference from the rotated
entry gives a bound on the whole sum when the rotation is apart from
one. The calculation uses the actual Gaussian folds and remaining
positive denominators.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCycleCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply sum_canonical)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalLowerBounds (lower cancel_bounded_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the translated fold agrees with the original fold, each rotated
entry is within A/D of its translated entry, and the rotation is at
distance at least 1/B from one, the actual cycle sum has norm at most
`N*A*B/D`. -/
theorem cancellation_of_rotation (f g : PTm 2) (N x y r A D B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] sum g N y ≐ sum f N x)
    (apart : Γ ⊢[PRAAx] lower (qsub r qone) one B)
    (errors : Γ ⊢[PRAAx] termsDistance (multiplyBody f) g N (pairT r x) y A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) (N * A * B) D := by
  let S := sum f N x
  have defect := distance_congr (sum_multiply f r N x) hs (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hD errors)
  have canonical := sum_canonical (Γ := Γ) f N x
  have difference : Γ ⊢[PRAAx] qsub (qmul r S) S ≐ qmul S (qsub r qone) :=
    (qsub_congr (qmul_commutative r S) (qmul_one_right S canonical).eqSymm).eqTrans
      (multiplication_difference S r qone)
  exact cancel_bounded_product S (qsub r qone) (N * A) D B canonical hD hB apart
    (bound_congr difference (.eqRefl _) (.eqRefl _) defect)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterCycleCancellation
