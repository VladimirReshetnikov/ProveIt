import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGramTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinorDenominator

/-!
# The ambient cut lower bound in the original marked coordinates

Compute the minor denominator cost from the original restricted value
rows. Transport the resulting bound to the pullback of the filling Gram
matrix along the marked coordinates of the presented subspace.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramLower

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator (tableLcmDen)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE rationalLE_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowCoordinateSupport (ambientOmegaProduct)
open TerminalRowMinorDenominator (ambient_product_fraction_le_subspace_gram_computed_lcm)
open TerminalFillingValueRows (valueRows)
open TerminalFillingGramTransport (coordinateGram restricted_value_gram_det)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original ambient value rows bound the marked Gram determinant of the
chosen numerical subspace, at the lcm scale of the actual restricted cells. -/
theorem ambient_lower_on_marked_coordinates (w : PTm 2) (F X W b N V k x : PTm n)
    (hW : Γ ⊢[PRAAx] shape W k V) (hRank : Γ ⊢[PRAAx] rank W k V ≐ k)
    (hb : Γ ⊢[PRAAx] le one b) :
    let B := valueRows F X b N V
    let T := transpose W k V
    let E := tableLcmDen (rightMap B T b V k)
    let D := pw E k
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V k x)) (factorial k * (D*D)))
      (fstT (scalarDet (coordinateGram w F (rightMap X T N V k) b N k x) k)) :=
  rationalLE_congr (.eqRefl _) (congrFst (restricted_value_gram_det w F X (transpose W k V) b N V k x))
    (ambient_product_fraction_le_subspace_gram_computed_lcm w (valueRows F X b N V) W b k V x
      (right_map_shape F X b N V) hW hRank hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGramLower
