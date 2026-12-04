import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCoordinates
import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct
import IPRADerivations.Analysis.Gamma.EulerProducts.Convexity.GaussianGammaEulerRationalLogOrder
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Names.Scaling.GaussianNaturalScaleProductName
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianPositiveExponentialOrderReflection
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.Core.EuclidLemma

/-!
# The original logarithmic charge for finite source projection

Bound the selected finite group by the group order from the source
estimate and take the logarithm of the exact factor c q⁴. The original
logarithm product and power identities give a class charge plus four
copies of the group logarithm.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionLogCharge

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (projectionFactor)
open GaussianPositiveRationalLogarithm (logF data source name_regular)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianPositiveRationalLogarithmProperness (original_logarithm_proper)
open GaussianEulerPositiveTimePowerProduct (logarithm_product logSumData)
open GaussianNameArithmetic (addF addData add_fast multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_to_diagonal cross_trans)
open GaussianNamedPositiveExponentialOrder (realOrder sampleOrder order_at positiveSamples)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianRadiusExponentialName (input)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open GaussianRationalHorner (qzero subst_qzero)
open RationalArgmin (rationalLE_congr)
open GaussianNamedRealOrderTransport (transport)
open GaussianGammaEulerRationalLogOrder (add_order order_refl)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianNaturalScaleProductName (productF productData scale_product_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalHorner (positive_product)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "four" => num 4

/-- The actual name of four copies of the source group logarithm. -/
def groupChargeF : PR 2 := productF logF

def groupChargeData (G : PTm n) : PTm n := productData logF four (data G one)

/-- The class charge plus the four group logarithms in the original argument. -/
def combinedChargeF (h : PR 2) : PR 2 := addF h groupChargeF

def combinedChargeData (G v : PTm n) : PTm n := addData v (groupChargeData G)

private theorem fourth_value (q : PTm n) : Γ ⊢[PRAAx] pw q (num 4) ≐ (q*q)*(q*q) := by
  have square : Γ ⊢[PRAAx] pw q two ≐ q*q := (pw_succ q one).eqTrans (congrMul (pw_one q) (.eqRefl _))
  have e : Γ ⊢[PRAAx] num 4 ≐ two+two := by ipra_ring
  exact (congrAp2 powF e (.eqRefl q)).eqTrans ((pw_add q two two).eqTrans (congrMul square square))

/-- The original finite factor remains positive for a positive class count
and a nonempty selected group. -/
theorem projection_factor_positive (c q : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (projectionFactor c q) := by
  have sq := positive_product _ _ hq hq
  exact positive_product _ _ hc (positive_product _ _ sq sq)

/-- At every natural exponent, the original logarithm of the literal
positive integer power agrees with the original natural-scale product. -/
theorem logarithm_natural_power (G m : PTm n) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] crossEquivalent logF (productF logF)
      (data (pw G m) one) (productData logF m (data G one)) := by
  let P := pw G m
  let Q := pw (one : PTm n) m
  have hP := pw_one_le hG m
  have hQ : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl _) (pw_base_one m).eqSymm (le_refl one)
  have den : Γ ⊢[PRAAx] P*Q ≐ one*P :=
    (congrMul (.eqRefl _) (pw_base_one m)).eqTrans (mul_comm _ _)
  let H := GaussianHarmonicLogarithmName.nameF
  let X := GaussianHarmonicLogarithmName.data G one
  let Z := data G one
  let T := naturalPoint (m : PTm n)
  have hs : Γ ⊢[PRAAx] source G one := .andI hG (le_refl one)
  have hc := constant_regular (Γ := Γ) T
  have hx := GaussianHarmonicLogarithmName.name_regular G one hs
  have hz := name_regular G one hs
  have power := GaussianHarmonicLogarithmPower.original_logarithm_power G one m hs
  have scale := scale_product_cross H m m (GaussianHarmonicLogarithmPower.radius G one) X
    (GaussianHarmonicLogarithmPower.original_input G one hs) (le_refl m)
  have identity := cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original G one hs)
  have mapped := multiply_equivalent constantF constantF H logF T T X Z hc hc hx hz
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hc)) (cross_to_diagonal _ _ _ _ identity)
  exact cross_trans _ _ _ _ _ _
    (original_logarithm_proper P one P Q (.andI hP (le_refl one)) (.andI hP hQ) den)
    (cross_trans _ _ _ _ _ _ power (cross_trans _ _ _ _ _ _ scale mapped))

/-- Bound the exact source factor logarithm by the supplied class logarithm charge
plus four copies of the logarithm of the original group-order upper bound. -/
theorem projection_log_charge (h : PR 2) (c q G v : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) (hqG : Γ ⊢[PRAAx] le q G)
    (hv : Γ ⊢[PRAAx] pointCN h v)
    (classLog : Γ ⊢[PRAAx] realOrder logF h (data c one) v) :
    Γ ⊢[PRAAx] realOrder logF (combinedChargeF h) (data (projectionFactor c q) one) (combinedChargeData G v) := by
  let W := projectionFactor c q
  let P := pw G four
  let Q := c*P
  let D := data c one
  let V := data P one
  have hG := le_trans hq hqG
  have hcL : Γ ⊢[PRAAx] source c one := .andI hc (le_refl one)
  have hPL : Γ ⊢[PRAAx] source P one := .andI (pw_one_le hG four) (le_refl one)
  have hQL : Γ ⊢[PRAAx] source Q one := .andI
    (positive_product _ _ hc hPL.andE₁) (le_refl one)
  have hWL : Γ ⊢[PRAAx] source W one := .andI (projection_factor_positive c q hc hq) (le_refl one)
  have square := LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono hqG hqG
  have raw := mul_le_mul_left c (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono square square)
  have cap : Γ ⊢[PRAAx] le (W*one) (one*Q) :=
    le_congr (Common.mul_one_right _).eqSymm
      ((congrMul (.eqRefl c) (fourth_value G).eqSymm).eqTrans (one_mul Q).eqSymm) raw
  have first := logarithm_order W one Q one hWL hQL cap
  have equiv := logarithm_product c one P one (.andI hcL hPL)
  have productSource : Γ ⊢[PRAAx] source Q (one*one) :=
    .andI hQL.andE₁ (positive_product _ _ (le_refl one) (le_refl one))
  have product := cross_trans _ _ _ _ _ _
    (original_logarithm_proper Q one Q (one*one) hQL productSource (by ipra_ring)) equiv
  have group := transport logF logF logF groupChargeF V V V (groupChargeData G)
    (cross_refl _ _ (name_regular P one hPL)) (logarithm_natural_power G four hG)
    (order_refl _ _ (name_regular P one hPL))
  have sum := add_order logF h logF groupChargeF D v V (groupChargeData G) classLog group
  have gt := multiply_fast constantF logF (naturalPoint four) (data G one) (constant_regular _)
    (name_regular G one (.andI hG (le_refl one)))
  have same := cross_refl _ _ (add_fast h groupChargeF v (groupChargeData G) hv gt)
  have last := transport logF (addF logF logF) (combinedChargeF h) (combinedChargeF h) (data Q one)
    (logSumData c one P one) (combinedChargeData G v) (combinedChargeData G v) product same sum
  exact order_trans _ _ _ _ _ _ first last

/-- Charge the exact projection factor against the source's final exponent. -/
theorem projection_log_budget (h k : PR 2) (c q G v u : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) (hqG : Γ ⊢[PRAAx] le q G)
    (hv : Γ ⊢[PRAAx] pointCN h v)
    (classLog : Γ ⊢[PRAAx] realOrder logF h (data c one) v)
    (budget : Γ ⊢[PRAAx] realOrder (combinedChargeF h) k (combinedChargeData G v) u) :
    Γ ⊢[PRAAx] realOrder logF k (data (projectionFactor c q) one) u :=
  order_trans _ _ _ _ _ _ (projection_log_charge h c q G v hc hq hqG hv classLog) budget

private theorem ordered_log_positive (c : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] positiveSamples GaussianHarmonicLogarithmName.nameF (GaussianHarmonicLogarithmName.data c one) := by
  let H := GaussianHarmonicLogarithmName.nameF
  let x := GaussianHarmonicLogarithmName.data c one
  have cmp := GaussianHarmonicLogarithmName.above_one_samples (Γ := Γ) c one hc
  have r := GaussianHarmonicLogarithmName.real_samples (Γ := Γ) c one
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let c' := Syn.shift c
  let x' := GaussianHarmonicLogarithmName.data c' one
  let p : PTm (n+1) := var 0
  have cmp' : Δ ⊢[PRAAx] sampleOrder constantF H qzero x' := by
    simpa only [Δ, H, x', c', Fm.shift, Syn.shift, GaussianNamedPositiveExponentialOrder.subst_sampleOrder,
      GaussianHarmonicLogarithmName.subst_data, subst_qzero, PTm.subst_succ, PTm.subst_zero] using cmp.shift
  have r' : Δ ⊢[PRAAx] realSamples H x' := by
    simpa only [Δ, H, x', c', Fm.shift, Syn.shift, GaussianSignedNameExponentialOrder.subst_realSamples,
      GaussianHarmonicLogarithmName.subst_data, PTm.subst_succ, PTm.subst_zero] using r.shift
  have z := (congrFst (GaussianGammaCanonicalExponent.constant_at (Γ := Δ) p (qzero : PTm (n+1)))).eqTrans
    RationalGaussianRealPart.real_zero
  have nonneg := rationalLE_congr z (.eqRefl _) (order_at constantF H qzero x' p cmp')
  have sign := GaussianRationalL1.nonnegative_of_lower _ _ (natCode_nonnegative (Γ := Δ) zero) nonneg
  simpa only [Δ, H, x, x', c', p, Syn.shift, GaussianHarmonicLogarithmName.subst_data, PTm.subst_succ, GaussianPositiveRealArithmetic.positive, one,
    PTm.subst_zero] using
    (Prf.andI (real_sample_at H x' p r').andE₂ sign :
      Δ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive (ap2 H p x'))

/-- Reflect the original class-count estimate c ≤ exp(v) through the
positive exponential using the original logarithm of c. -/
theorem class_log_of_exp_bound (h : PR 2) (c R v : PTm n)
    (hc : Γ ⊢[PRAAx] le one c)
    (hv : Γ ⊢[PRAAx] input h R v) (hr : Γ ⊢[PRAAx] realSamples h v) (hp : Γ ⊢[PRAAx] positiveSamples h v)
    (count : Γ ⊢[PRAAx] realOrder constantF (GaussianRadiusExponentialName.nameF h)
      (naturalPoint c) (GaussianRadiusExponentialName.data R v)) :
    Γ ⊢[PRAAx] realOrder logF h (data c one) v := by
  let H := GaussianHarmonicLogarithmName.nameF
  let x := GaussianHarmonicLogarithmName.data c one
  let S := GaussianNameBounds.U H x
  let L := data c one
  let A := GaussianPositiveRationalLogarithm.radius c one
  have hs : Γ ⊢[PRAAx] source c one := .andI hc (le_refl one)
  have he := GaussianHarmonicLogarithmName.cross_original c one hs
  have hx : Γ ⊢[PRAAx] input H S x := GaussianGammaFiniteApproximantName.exponential_input H x
    (GaussianHarmonicLogarithmName.name_regular c one hs)
  have exp := GaussianExponentialRadiusIndependence.independent_radii_proper logF H A S L x
    (GaussianPositiveRationalLogarithm.exponential_input c one hs) hx he
  have constant := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ exp)
    (GaussianPositiveRationalLogarithm.exponential_fraction c one hs)
  have cmp := transport _ _ _ _ _ _ _ _ constant (cross_refl _ _ (GaussianRadiusExponentialName.name_regular h R v hv)) count
  have reflected := GaussianPositiveExponentialOrderReflection.exponential_reflects_order H h S R x v hx hv
    (GaussianHarmonicLogarithmName.real_samples c one) hr (ordered_log_positive c hc) hp cmp
  exact transport logF H h h L x v v he (cross_refl _ _ hv.andE₁) reflected

/-- The original exponential class-count cap and finite group bound pay
the exact logarithm of the projection factor at the source scale. -/
theorem projection_log_budget_of_class_exp (h k : PR 2) (c q G R v u : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) (hqG : Γ ⊢[PRAAx] le q G)
    (hv : Γ ⊢[PRAAx] input h R v) (hr : Γ ⊢[PRAAx] realSamples h v) (hp : Γ ⊢[PRAAx] positiveSamples h v)
    (count : Γ ⊢[PRAAx] realOrder constantF (GaussianRadiusExponentialName.nameF h)
      (naturalPoint c) (GaussianRadiusExponentialName.data R v))
    (budget : Γ ⊢[PRAAx] realOrder (combinedChargeF h) k (combinedChargeData G v) u) :
    Γ ⊢[PRAAx] realOrder logF k (data (projectionFactor c q) one) u :=
  projection_log_budget h k c q G v u hc hq hqG hv.andE₁
    (class_log_of_exp_bound h c R v hc hv hr hp count) budget

/-- Use the original divisibility of the selected group order into the
positive group-order bound in the source. -/
theorem projection_log_budget_of_source_count (h k : PR 2) (c q G R v u : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G)
    (divides : Γ ⊢[PRAAx] dvd q G)
    (hv : Γ ⊢[PRAAx] input h R v) (hr : Γ ⊢[PRAAx] realSamples h v) (hp : Γ ⊢[PRAAx] positiveSamples h v)
    (count : Γ ⊢[PRAAx] realOrder constantF (GaussianRadiusExponentialName.nameF h)
      (naturalPoint c) (GaussianRadiusExponentialName.data R v))
    (budget : Γ ⊢[PRAAx] realOrder (combinedChargeF h) k (combinedChargeData G v) u) :
    Γ ⊢[PRAAx] realOrder logF k (data (projectionFactor c q) one) u := by
  have q' := Common.pos_of_one_le hq
  have qG := dvd_le (dvd_congr_left q' divides) (Common.pos_of_one_le hG)
  exact projection_log_budget_of_class_exp h k c q G R v u hc hq (le_congr q'.eqSymm (.eqRefl G) qG)
    hv hr hp count budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionLogCharge
