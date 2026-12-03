import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeConjugation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm

/-!
# Finite-place comparison for the actual monic norm

A comparison table with nonzero determinant can be checked against the
actual monic multiplication table. The checker computes the required
prime-power precision from the comparison determinant itself.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicPlaceComparison

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantPrimeCongruence (referenceResidueBit determinant_valuation_of_reference)
open RationalDeterminantPrimeConjugation (conjugationBit determinant_valuation_of_conjugation)
open RationalPrimeValuation (nonzero value place_factor_of_value inverse_place_factor_of_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparisonBit (p F G B m : PTm n) : PTm n :=
  referenceResidueBit p (multiplicationMatrix F G m) B m

theorem norm_valuation_of_comparison (p F G B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] comparisonBit p F G B m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (value p (determinant B m)) :=
  determinant_valuation_of_reference p (multiplicationMatrix F G m) B m hp hB h

def placeComparison (p F G B m : PTm n) : Fm PTm n :=
  let q := norm F G m
  let r := value p (determinant B m)
  (placeFactor p (zabs (numeratorOf q)) (denominatorOf q) ≐ pw p (monus r.pos r.neg)) ⋏
    (placeFactor p (denominatorOf q) (zabs (numeratorOf q)) ≐ pw p (monus r.neg r.pos))

theorem place_comparison (p F G B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] comparisonBit p F G B m ≐ one) :
    Γ ⊢[PRAAx] placeComparison p F G B m :=
  let hv := (norm_valuation_of_comparison p F G B m hp hB h).andE₂
  .andI (place_factor_of_value p _ _ hp hv) (inverse_place_factor_of_value p _ _ hp hv)

theorem actual_norm_comparison_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 0) ⟶ nonzero (determinant (var 3) (var 4)) ⟶ comparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) ≐ one ⟶
      (nonzero (norm (var 1) (var 2) (var 4)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 4))) (value (var 0) (determinant (var 3) (var 4)))) ⋏
      placeComparison (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (.impI (.impI (.impI (.andI
    (norm_valuation_of_comparison _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0)
    (place_comparison _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0)))))

/-- Check the change of basis on the actual two products, with the
precision computed from the right-hand product determinant. -/
def basisComparisonBit (p F G D E m : PTm n) : PTm n :=
  conjugationBit p (multiplicationMatrix F G m) D E m

theorem norm_valuation_of_basis_comparison (p F G D E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m)) (hE : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] basisComparisonBit p F G D E m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (value p (determinant D m)) :=
  determinant_valuation_of_conjugation p (multiplicationMatrix F G m) D E m hp hD hE h

theorem place_comparison_of_basis (p F G D E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m)) (hE : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] basisComparisonBit p F G D E m ≐ one) :
    Γ ⊢[PRAAx] placeComparison p F G D m :=
  let hv := (norm_valuation_of_basis_comparison p F G D E m hp hD hE h).andE₂
  .andI (place_factor_of_value p _ _ hp hv) (inverse_place_factor_of_value p _ _ hp hv)

theorem actual_norm_basis_comparison_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (prime (var 0) ⟶ nonzero (determinant (var 3) (var 5)) ⟶ nonzero (determinant (var 4) (var 5)) ⟶
      basisComparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ≐ one ⟶
      (nonzero (norm (var 1) (var 2) (var 5)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 5))) (value (var 0) (determinant (var 3) (var 5)))) ⋏
      placeComparison (var 0) (var 1) (var 2) (var 3) (var 5)) :=
  closeUniv 6 (.impI (.impI (.impI (.impI (.andI
    (norm_valuation_of_basis_comparison _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)
    (place_comparison_of_basis _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.RationalMonicPlaceComparison
