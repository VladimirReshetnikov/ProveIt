import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianApproximateDeterminantConjugation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm

/-!
# Comparison of the actual rational norm with a presented embedding product

An approximate change of basis applies directly to the embedded
original multiplication matrix. The diagonal product of the
presented triangular matrix then approximates the original rational
norm with the checked entry residual and reciprocal determinant
budget.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicApproximateEmbeddingNorm

open_ipra
open GaussianApproximateDeterminantConjugation (input reciprocalBound triangular_product_error)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianScalarTriangularDeterminant (triangular diagonalProduct)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm norm_embedding embeddedMatrix)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_product_error (F G D E m B P Q L : PTm n)
    (hE : Γ ⊢[PRAAx] reciprocalBound E m L) (hD : Γ ⊢[PRAAx] triangular D m)
    (h : Γ ⊢[PRAAx] input (embeddedMatrix F G m) D E m B P Q) : Γ ⊢[PRAAx]
    distanceBounded (embed (norm F G m)) (diagonalProduct D m) ((sensitivity m B*P)*L) Q :=
  distance_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (triangular_product_error (embeddedMatrix F G m) D E m B P Q L hE hD h)

theorem actual_norm_product_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (reciprocalBound (var 3) (var 4) (var 8) ⟶ triangular (var 2) (var 4) ⟶
      input (embeddedMatrix (var 0) (var 1) (var 4)) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) ⟶
      distanceBounded (embed (norm (var 0) (var 1) (var 4))) (diagonalProduct (var 2) (var 4))
        ((sensitivity (var 4) (var 5)*var 6)*var 8) (var 7)) :=
  closeUniv 9 (.impI (.impI (.impI (norm_product_error _ _ _ _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.RationalMonicApproximateEmbeddingNorm
