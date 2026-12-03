import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! The finite reciprocal-square tail estimate compares the two original
prefix sums without any condition on the width of the added interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReciprocalSquareCutoff

open_ipra
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_distance (f : PTm 2) (N L C D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] rows (offB f) N C D (pairT N x)) :
    Γ ⊢[PRAAx] distanceBounded (sum f (N+L) x) (sum f N x) C (D*N) := by
  have e := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) f N L x) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB f) L (pairT N x)))
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (tail_bound _ _ _ _ _ _ hN hD hrows)

end LeanProofs.IPRA.Analysis.GaussianReciprocalSquareCutoff
