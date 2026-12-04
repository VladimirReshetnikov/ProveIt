import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionScale

/-!
# The original upper bound for the group-order logarithm

The two primes of the principal level have the same number of chosen
places. Bound their respective general linear group counts by the
numbers of square matrices. This gives the original integer upper bound
`(p₀*p₁)^((r*t)^2*f)`. Its logarithm is the named natural multiple of
the logarithm of the original level, which the source scale bounds by
`exp(32*logX)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGroupScaleBound

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectionLogCharge (logarithm_natural_power)
open TerminalSourceProjectionScale (powerData)
open GaussianPositiveRationalLogarithm (source logF data radius)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianNaturalScaleProductName (productF productData)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedRealOrderTransport (transport)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The matrix-entry count at every chosen place, times the number of places above one prime. -/
def groupExponent (r t f : PTm n) : PTm n := (r*t)*(r*t)*f

ipra_subst groupExponent

/-- Bound the actual two-prime product of local general linear group counts.
The local bounds count all square matrices of the original rank `r*t`. -/
theorem chosen_group_order_bound (G p₀ p₁ r t f C₀ C₁ : PTm n)
    (read : Γ ⊢[PRAAx] G ≐ pw C₀ f*pw C₁ f)
    (firstPresent : Γ ⊢[PRAAx] le one C₀) (secondPresent : Γ ⊢[PRAAx] le one C₁)
    (firstMatrices : Γ ⊢[PRAAx] le C₀ (pw p₀ ((r*t)*(r*t))))
    (secondMatrices : Γ ⊢[PRAAx] le C₁ (pw p₁ ((r*t)*(r*t)))) :
    Γ ⊢[PRAAx] (le one G) ⋏ (le G (pw (p₀*p₁) (groupExponent r t f))) := by
  let d := (r*t)*(r*t)
  have positive := positive_product _ _ (pw_one_le firstPresent f) (pw_one_le secondPresent f)
  have product := le_mul_mono (pw_le_pw f firstMatrices) (pw_le_pw f secondMatrices)
  have readBound : Γ ⊢[PRAAx] pw (pw p₀ d) f*pw (pw p₁ d) f ≐ pw (p₀*p₁) (groupExponent r t f) :=
    (congrMul (pw_pow p₀ d f) (pw_pow p₁ d f)).eqTrans (pw_mul_bases p₀ p₁ (d*f)).eqSymm
  exact .andI (le_congr (.eqRefl _) read.eqSymm positive) (le_congr read.eqSymm readBound product)

/-- The literal integer group order satisfies the exact named upstream
estimate consumed by the native projection covolume theorem. -/
theorem chosen_group_log_bound (X G p₀ p₁ r t f C₀ C₁ : PTm n)
    (hx : Γ ⊢[PRAAx] le one X)
    (hp₀ : Γ ⊢[PRAAx] le one p₀) (hp₁ : Γ ⊢[PRAAx] le one p₁)
    (read : Γ ⊢[PRAAx] G ≐ pw C₀ f*pw C₁ f)
    (firstPresent : Γ ⊢[PRAAx] le one C₀) (secondPresent : Γ ⊢[PRAAx] le one C₁)
    (firstMatrices : Γ ⊢[PRAAx] le C₀ (pw p₀ ((r*t)*(r*t))))
    (secondMatrices : Γ ⊢[PRAAx] le C₁ (pw p₁ ((r*t)*(r*t))))
    (scale : Γ ⊢[PRAAx] realOrder (productF logF) (expF logF)
      (productData logF (groupExponent r t f) (data (p₀*p₁) one))
      (powerData (num 32) (radius X one) (data X one))) :
    Γ ⊢[PRAAx] realOrder logF (expF logF) (data G one)
      (powerData (num 32) (radius X one) (data X one)) := by
  let M := p₀*p₁
  let d := groupExponent r t f
  let U := pw M d
  let cap := powerData (num 32) (radius X one) (data X one)
  have groups := chosen_group_order_bound G p₀ p₁ r t f C₀ C₁ read
    firstPresent secondPresent firstMatrices secondMatrices
  have hp := positive_product _ _ hp₀ hp₁
  have hU := pw_one_le hp d
  have naturalBound : Γ ⊢[PRAAx] le (G*one) (one*U) :=
    le_congr (Common.mul_one_right G).eqSymm (one_mul U).eqSymm groups.andE₂
  have first := logarithm_order G one U one (.andI groups.andE₁ (le_refl one)) (.andI hU (le_refl one)) naturalBound
  have identity := logarithm_natural_power M d hp
  have hi := GaussianPositiveRationalLogarithm.exponential_input X one (.andI hx (le_refl one))
  have stage := GaussianBoundedIntegerExponentialSample.stage_input logF (num 32) (num 32)
    (radius X one) (data X one) hi (le_refl _)
  have reg : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN (expF logF) cap :=
    GaussianRadiusExponentialName.name_regular _ _ _ stage
  have remaining := transport logF (productF logF) (expF logF) (expF logF) (data U one)
    (productData logF d (data M one)) cap cap identity (cross_refl _ _ reg) scale
  exact order_trans _ _ _ _ _ _ first remaining

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceGroupScaleBound
