import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminant

/-!
# The nonidentity residue products of the carrying determinant vanish
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutationProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant (identityRank)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector pivotMatrix)
open HeckeColengthPivotPermutation (outsideMismatch nonidentity_pivot_factor_zero)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open HeckeColengthResidueDeterminant (productTerm product_term_zero_at)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every nonidentity term of the actual carrying determinant has zero
product in the original residue algebra. -/
theorem nonidentity_pivot_product_zero (P C F a p m r : PTm k)
    (hr : Γ ⊢[PRAAx] lt r (count m)) (hne : Γ ⊢[PRAAx] neg (r ≐ identityRank m)) :
    Γ ⊢[PRAAx] zeroCoordinates (productTerm (modulus P) (productTable P C) (width P)
      (unitVector P) (pivotMatrix P C F a p m) m r) (width P) := by
  let j := outsideMismatch m (wordCode m r) p
  have hit := nonidentity_pivot_factor_zero P C F a p m r hr hne
  exact product_term_zero_at _ _ _ _ _ _ _ j hit.andE₁
    (zero_coordinates_congr _ hit.andE₂.eqSymm (packed_zero_coordinates (modulus P) (width P)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutationProduct
