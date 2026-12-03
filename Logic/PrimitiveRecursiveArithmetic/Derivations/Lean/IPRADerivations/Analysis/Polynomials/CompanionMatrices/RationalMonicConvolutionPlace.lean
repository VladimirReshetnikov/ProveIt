import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionNorm
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-!
# Signed prime exponent of the computed monic product remainder

The computed product remainder inherits the sum of the signed prime
exponents of the two original computed norms.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicConvolutionPlace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicScalarNorm (norm)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (value nonzero congr_value value_multiply)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remainder_valuation (F G H m p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hLen : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hH : Γ ⊢[PRAAx] rowShape H m zero)
    (nG : Γ ⊢[PRAAx] nonzero (norm F G m)) (nH : Γ ⊢[PRAAx] nonzero (norm F H m)) : Γ ⊢[PRAAx]
    nonzero (norm F (productRemainder F G H m) m) ⋏
      ZT.eq (value p (norm F (productRemainder F G H m) m))
        (value p (norm F G m) + value p (norm F H m)) := by
  have product := value_multiply p (norm F G m) (norm F H m) hp nG nH
  have e := RationalMonicConvolutionNorm.norm_multiply_remainder F G H m hm hLen hF hG hH
  have transfer := congr_value p (norm F (productRemainder F G H m) m) _ hp product.andE₁ e
  exact .andI transfer.andE₁ (ZT.derive ((ZT.toZ_eq transfer.andE₂).trans (ZT.toZ_eq product.andE₂)))

theorem actual_remainder_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 4) ⟶ le one (var 3) ⟶ length (var 0) ≐ var 3 ⟶
      rowShape (var 0) (var 3) zero ⟶ rowShape (var 1) (var 3) zero ⟶ rowShape (var 2) (var 3) zero ⟶
      nonzero (norm (var 0) (var 1) (var 3)) ⟶ nonzero (norm (var 0) (var 2) (var 3)) ⟶
      nonzero (norm (var 0) (productRemainder (var 0) (var 1) (var 2) (var 3)) (var 3)) ⋏
        ZT.eq (value (var 4) (norm (var 0) (productRemainder (var 0) (var 1) (var 2) (var 3)) (var 3)))
          (value (var 4) (norm (var 0) (var 1) (var 3)) + value (var 4) (norm (var 0) (var 2) (var 3)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI (.impI (.impI
    (remainder_valuation _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk.wk
      Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))))))

end LeanProofs.IPRA.Analysis.RationalMonicConvolutionPlace
