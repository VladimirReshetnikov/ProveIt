import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicHeightFromRootProducts
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianComputedCharacteristicRootBounds

/-!
# A computed archimedean bound for the actual rational monic norm

The literal matrix computes a characteristic coefficient radius. The
checked root-product estimate at that radius supplies the
archimedean hypothesis of the finite-height comparison.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicComputedArchimedeanBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (powerCaps numeratorProduct denominatorProduct)
open GaussianComputedCharacteristicRootBounds (radius cofinal_bound)
open RationalMonicScalarNorm (norm embeddedMatrix)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open RationalMonicFiniteHeight (primeCertificates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (F G m : PTm n) : PTm n := pw (radius (embeddedMatrix F G m) m) m

theorem norm_power_bound (F G m S : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    le (zabs (numeratorOf (power (norm F G m) S))) (pw (budget F G m) S*denominatorOf (power (norm F G m) S)) :=
  le_congr ((congrMul (GaussianPolynomialPerturbation.one_power S) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
    (RationalMonicArchimedeanBound.norm_power_bound F G m S (budget F G m) one zero
      hm (le_refl one) (cofinal_bound _ _ hm))

theorem norm_height_bound (F G T W N S m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] nonzero (norm F G m))
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) N)
    (hl : Γ ⊢[PRAAx] primeCertificates F G T W N S m) : Γ ⊢[PRAAx]
    le (denominatorProduct (powerCaps T N m) N)
      (pw (budget F G m) S * numeratorProduct (powerCaps T N m) N) :=
  le_congr ((congrMul (GaussianPolynomialPerturbation.one_power S) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
    (RationalMonicHeightFromRootProducts.norm_height F G T W N S m (budget F G m) one zero
      hm (le_refl one) hx hc hl (cofinal_bound _ _ hm))

theorem actual_computed_norm_power_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 2) ⟶
      le (zabs (numeratorOf (power (norm (var 0) (var 1) (var 2)) (var 3))))
        (pw (budget (var 0) (var 1) (var 2)) (var 3)*denominatorOf (power (norm (var 0) (var 1) (var 2)) (var 3)))) :=
  closeUniv 4 (.impI (norm_power_bound _ _ _ _ Prf.hyp0))

theorem actual_computed_norm_height_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (le one (var 6) ⟶ nonzero (norm (var 0) (var 1) (var 6)) ⟶
      lt (denominatorOf (power (norm (var 0) (var 1) (var 6)) (var 5))) (var 4) ⟶
      primeCertificates (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      le (denominatorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))
        (pw (budget (var 0) (var 1) (var 6)) (var 5) * numeratorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))) :=
  closeUniv 7 (.impI (.impI (.impI (.impI (norm_height_bound _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicComputedArchimedeanBound
