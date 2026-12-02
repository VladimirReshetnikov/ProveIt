import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowSignedFiber
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowWeightedMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-!
# Weighted squared minors in the actual Gram determinant expansion

Each original signed fiber of the weighted Gram expansion is the natural
row weight product times the conjugated row determinant multiplied by
that same determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedFiber

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantTranspose (scalar_det_transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point point_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open TerminalRowOrdering (rowProduct)
open TerminalRowMultiplicity (digitRows)
open TerminalRowMinor (rowMinor)
open TerminalRowSignedFiber (orderedFiberSum ordered_fiber_sum_eq)
open TerminalRowWeightedGram (weightedAdjoint)
open TerminalRowWeightedMinor (weighted_selected_minor weight_fold)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed ordered terms of a Gram fiber sum to the natural weight times the squared modulus. -/
theorem weighted_fiber_sum_eq (w : PTm 2) (A b N u x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] orderedFiberSum (weightedAdjoint w A b N x) A b N u ≐
      qmul (naturalPoint (rowProduct w (digitRows b N u) N x))
        (qmul (point (scalarDet (rowMinor A (digitRows b N u) N) N))
          (scalarDet (rowMinor A (digitRows b N u) N) N)) := by
  let P := digitRows b N u
  let D := scalarDet (rowMinor A P N) N
  have weight := weight_fold (Γ := Γ) w P N x
  have conjugate := point_congr (scalar_det_transpose (Γ := Γ) (rowMinor A P N) N)
  exact (ordered_fiber_sum_eq (weightedAdjoint w A b N x) A b N u hb).eqTrans
    ((qmul_congr ((weighted_selected_minor w A b N u x hb).eqTrans (qmul_congr weight conjugate)) (.eqRefl D)).eqTrans
      (qmul_associative _ _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedFiber
