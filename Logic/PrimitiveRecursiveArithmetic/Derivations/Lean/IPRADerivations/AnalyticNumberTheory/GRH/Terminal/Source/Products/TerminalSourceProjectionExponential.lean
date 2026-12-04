import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionProductOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionLogCharge
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealExponentialPositiveIncrement
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithm
import IPRADerivations.Analysis.Gamma.EulerProducts.Convexity.GaussianGammaEulerRationalLogOrder
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder

/-!
# The named exponential after the original finite projection

The exact factor from the class count and the group order is moved into the
exponent using the original positive-rational logarithm. A named order bound
for this logarithm pays the charge in the original chain exponent.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionExponential

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (projectedCoordinates projectionFactor projectionInputs)
open TerminalSourceProjectionProductOrder (source_projection_product_order)
open TerminalSourceShortNorm (sourceShortNorm)
open TerminalSourceProjectionLogCharge (projection_factor_positive combinedChargeF combinedChargeData
  projection_log_budget_of_source_count)
open GaussianRadiusExponentialName (nameF data input name_regular)
open GaussianNaturalScaleProductName (productF productData)
open GaussianCoefficientNameBounds (unit)
open GaussianNamedPositiveExponentialOrder (realOrder positiveSamples)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianEuclideanDistanceName (pointCN fraction)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_real (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] realSamples f x) (hg : Γ ⊢[PRAAx] realSamples g y) :
    Γ ⊢[PRAAx] realSamples (addF f g) (addData x y) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  have hF : Δ ⊢[PRAAx] realSamples f (Syn.shift x) := by simpa [Fm.shift, Syn.shift, Δ] using hf.shift
  have hG : Δ ⊢[PRAAx] realSamples g (Syn.shift y) := by simpa [Fm.shift, Syn.shift, Δ] using hg.shift
  simpa [realSamples, Syn.shift, Δ] using
    GaussianRealExponentialPositiveIncrement.sum_real_at f g (var 0) (Syn.shift x) (Syn.shift y) hF hG

/-- The exponent after charging the logarithm of the exact positive integer factor. -/
def chargedF (g : PR 2) : PR 2 := addF GaussianPositiveRationalLogarithm.logF g

def chargedData (W z : PTm n) : PTm n := addData (GaussianPositiveRationalLogarithm.data W one) z

def chargedRadius (g : PR 2) (W z : PTm n) : PTm n := GaussianNameBounds.U (chargedF g) (chargedData W z)

/-- The original scaled exponential equals the exponential after adding the exact logarithmic charge. -/
theorem original_projection_exponential (g : PR 2) (W R z : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hg : Γ ⊢[PRAAx] input g R z) :
    Γ ⊢[PRAAx] crossEquivalent (productF (nameF g)) (nameF (chargedF g))
      (productData (nameF g) W (data R z)) (data (chargedRadius g W z) (chargedData W z)) := by
  let L := GaussianPositiveRationalLogarithm.logF
  let a := GaussianPositiveRationalLogarithm.data W one
  let S := GaussianPositiveRationalLogarithm.radius W one
  have logSource : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source W one := .andI hW (le_refl one)
  have hl := GaussianPositiveRationalLogarithm.exponential_input W one logSource
  have sum := add_fast L g a z hl.andE₁ hg.andE₁
  have hs := exponential_input (chargedF g) (chargedData W z) sum
  have exp := GaussianPositiveRationalLogarithm.exponential_fraction W one logSource
  have replace := GaussianGammaAdjacentCutoff.multiply_cross constantF (nameF L) (nameF g) (nameF g)
    (naturalPoint W) (data S a) (data R z) (data R z) (constant_regular _)
    (name_regular L S a hl) (name_regular g R z hg) (name_regular g R z hg) (cross_symm _ _ _ _ exp)
    (cross_refl _ _ (name_regular g R z hg))
  exact cross_trans _ _ _ _ _ _ replace
    (GaussianGammaFoldedApproximantBalance.exponential_product_equivalent L g (chargedF g) S R (chargedRadius g W z)
      a z (chargedData W z) hl hg hs (cross_refl _ _ sum))

private theorem original_log_real (W : PTm n) :
    Γ ⊢[PRAAx] realSamples GaussianPositiveRationalLogarithm.logF (GaussianPositiveRationalLogarithm.data W one) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  simpa only [Δ, realSamples, Syn.shift, GaussianPositiveRationalLogarithm.subst_data, PTm.subst_succ, PTm.subst_zero,
    GaussianPositiveRationalLogarithm.sample] using Prf.andI
      (GaussianPositiveRationalLogarithm.sample_canonical (Γ := Δ) (var 0) (Syn.shift W) one)
      (GaussianPositiveRationalLogarithm.sample_axis (Γ := Δ) (var 0) (Syn.shift W) one)

/-- A named source comparison of `log W` with the original scale charge pays the product
bound at the sum of that charge and the original chain exponent. -/
theorem absorb_projection_charge (norm g h : PR 2) (W R x z u : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hn : Γ ⊢[PRAAx] pointCN norm x)
    (hg : Γ ⊢[PRAAx] input g R z) (gr : Γ ⊢[PRAAx] realSamples g z)
    (hu : Γ ⊢[PRAAx] pointCN h u) (ur : Γ ⊢[PRAAx] realSamples h u)
    (small : Γ ⊢[PRAAx] realOrder GaussianPositiveRationalLogarithm.logF h (GaussianPositiveRationalLogarithm.data W one) u)
    (bound : Γ ⊢[PRAAx] realOrder norm (productF (nameF g)) x (productData (nameF g) W (data R z))) :
    let v := addData u z
    Γ ⊢[PRAAx] realOrder norm (nameF (addF h g)) x (data (GaussianNameBounds.U (addF h g) v) v) := by
  intro v
  let L := GaussianPositiveRationalLogarithm.logF
  let a := GaussianPositiveRationalLogarithm.data W one
  have ls : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source W one := .andI hW (le_refl one)
  have hl := GaussianPositiveRationalLogarithm.name_regular W one ls
  have l := add_fast L g a z hl hg.andE₁
  have r := add_fast h g u z hu hg.andE₁
  have cmp := GaussianGammaEulerRationalLogOrder.add_order L h g g a u z z small
    (GaussianGammaEulerRationalLogOrder.order_refl g z hg.andE₁)
  have ex := GaussianNamedExponentialRealOrder.exponential_order (chargedF g) (addF h g) (chargedRadius g W z)
    (GaussianNameBounds.U (addF h g) v) (chargedData W z) v (exponential_input _ _ l) (exponential_input _ _ r)
    (add_real L g a z (original_log_real W) gr) (add_real h g u z ur gr) cmp
  have first := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_refl _ _ hn)
    (original_projection_exponential g W R z hW hg) bound
  exact GaussianEulerPowerChartTimeOrder.order_trans _ _ _ _ _ _ first ex

/-- Apply the exponential charge to the literal projected norm at every clock. -/
theorem source_projection_charged_order (norm g h : PR 2) (F c b N k q j radius x z E u : PTm n)
    (P : PTm (n+1)) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j k) (hn : Γ ⊢[PRAAx] pointCN norm x)
    (hg : Γ ⊢[PRAAx] input g radius z) (gr : Γ ⊢[PRAAx] realSamples g z)
    (hu : Γ ⊢[PRAAx] pointCN h u) (ur : Γ ⊢[PRAAx] realSamples h u)
    (read : Γ.map Fm.shift ⊢[PRAAx] fstT (ap2 norm (var 0) (Syn.shift x)) ≐
      sourceShortNorm (Syn.shift F) (projectedCoordinates P (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q))
        (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift j))
    (finite : Γ.map Fm.shift ⊢[PRAAx] projectionInputs (Syn.shift F) P (Syn.shift c) (Syn.shift b) (Syn.shift N)
      (Syn.shift q) (Syn.shift j) (add (fstT (ap2 (nameF g) (var 0) (data (Syn.shift radius) (Syn.shift z))))
        (fraction (Syn.shift E) (unit (var 0)))))
    (charge : Γ ⊢[PRAAx] realOrder GaussianPositiveRationalLogarithm.logF h
      (GaussianPositiveRationalLogarithm.data (projectionFactor c q) one) u) :
    let v := addData u z
    Γ ⊢[PRAAx] realOrder norm (nameF (addF h g)) x (data (GaussianNameBounds.U (addF h g) v) v) := by
  have factor := projection_factor_positive c q hc hq
  exact absorb_projection_charge norm g h (projectionFactor c q) radius x z u factor hn hg gr hu ur charge
    (source_projection_product_order norm g F c b N k q j radius x z E P hj hn hg gr read finite)

/-- The native source count and group-order budgets discharge the logarithmic
charge in the original named short norm estimate. -/
theorem source_projection_order_of_count (norm g h K : PR 2)
    (F c b N k q j radius x z E u G R v : PTm n) (P : PTm (n+1))
    (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G)
    (divides : Γ ⊢[PRAAx] dvd q G) (hj : Γ ⊢[PRAAx] lt j k)
    (hn : Γ ⊢[PRAAx] pointCN norm x) (hg : Γ ⊢[PRAAx] input g radius z) (gr : Γ ⊢[PRAAx] realSamples g z)
    (hK : Γ ⊢[PRAAx] pointCN K u) (Kr : Γ ⊢[PRAAx] realSamples K u)
    (hv : Γ ⊢[PRAAx] input h R v) (hr : Γ ⊢[PRAAx] realSamples h v) (hp : Γ ⊢[PRAAx] positiveSamples h v)
    (count : Γ ⊢[PRAAx] realOrder constantF (nameF h) (naturalPoint c) (data R v))
    (budget : Γ ⊢[PRAAx] realOrder (combinedChargeF h) K (combinedChargeData G v) u)
    (read : Γ.map Fm.shift ⊢[PRAAx] fstT (ap2 norm (var 0) (Syn.shift x)) ≐
      sourceShortNorm (Syn.shift F) (projectedCoordinates P (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q))
        (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift j))
    (finite : Γ.map Fm.shift ⊢[PRAAx] projectionInputs (Syn.shift F) P (Syn.shift c) (Syn.shift b) (Syn.shift N)
      (Syn.shift q) (Syn.shift j) (add (fstT (ap2 (nameF g) (var 0) (data (Syn.shift radius) (Syn.shift z))))
        (fraction (Syn.shift E) (unit (var 0))))) :
    let t := addData u z
    Γ ⊢[PRAAx] realOrder norm (nameF (addF K g)) x (data (GaussianNameBounds.U (addF K g) t) t) :=
  source_projection_charged_order norm g K F c b N k q j radius x z E u P hc hq hj hn hg gr hK Kr read finite
    (projection_log_budget_of_source_count h K c q G R v u hc hq hG divides hv hr hp count budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionExponential
