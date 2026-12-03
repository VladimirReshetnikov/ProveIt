import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicArchimedeanBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFiniteHeight

/-!
# The rational height inequality from characteristic-root products

The root reconstruction supplies the cleared archimedean comparison
for the same literal norm and scalar power used in the finite-place
calculation.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicHeightFromRootProducts

open_ipra
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open RationalMonicScalarNorm (norm embeddedMatrix)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf)
open RationalPrimeValuation (nonzero)
open RationalMonicFiniteHeight (primeCertificates norm_finite_height)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (powerCaps numeratorProduct denominatorProduct)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_height (F G T W N S m U V K : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hx : Γ ⊢[PRAAx] nonzero (norm F G m))
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) N)
    (hl : Γ ⊢[PRAAx] primeCertificates F G T W N S m)
    (ha : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K) : Γ ⊢[PRAAx]
    le (pw V S * denominatorProduct (powerCaps T N m) N)
      (pw U S * numeratorProduct (powerCaps T N m) N) :=
  norm_finite_height F G T W N S m (pw U S) (pw V S) hx hc hl
    (RationalMonicArchimedeanBound.norm_power_bound F G m S U V K hm hv ha)

theorem actual_norm_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (le one (var 6) ⟶ le one (var 8) ⟶ nonzero (norm (var 0) (var 1) (var 6)) ⟶
      lt (denominatorOf (power (norm (var 0) (var 1) (var 6)) (var 5))) (var 4) ⟶
      primeCertificates (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      rootProductBounds (embeddedMatrix (var 0) (var 1) (var 6)) (var 6) (var 7) (var 8) (var 9) ⟶
      le (pw (var 8) (var 5) * denominatorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))
        (pw (var 7) (var 5) * numeratorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))) :=
  closeUniv 10 (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_height _ _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk
      Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))))

end LeanProofs.IPRA.Analysis.RationalMonicHeightFromRootProducts
