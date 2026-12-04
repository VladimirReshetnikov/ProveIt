import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterLogIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalPositiveCoefficientIncrement

import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural

/-!
# Variation of the original Taylor weight at the outer radius

The change in the logarithm and the change in the inverse anchor power
separately charge one residual product, uniformly in the degree.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_le power_diff)
open ComplexLogarithmRemainder (oneCode scale)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm)
open GaussianFactorBudget (power_positive)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product qadd qmul qmul_canonical
  represents_congr represents_rescale)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded qsub qsub_represents)
open GaussianRationalPowerDifference (distance_refl_zero product_difference)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum power qone)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical coefficient_congr coefficient_zero)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterExponentialTelescope (gainNumerator gainDenominator gainNumeratorAt gainDenominatorAt stride_positive_at)
open NonprincipalOuterLogIncrement (commonDenominatorAt commonJumpAt common_denominator_positive_at
  scaled_log_common_representations_at scaled_log_increment_bound_at)
open NonprincipalOuterMeshExponential (meshLength scaledLogAt scaled_log_positive_at scaled_mesh_scalar_sum_order_at)
open NonprincipalPositiveCoefficientIncrement (coefficient_distance_of_order)
open NonprincipalTaylorUnitWeight (scaled_weight_distance unsignedScaledWeight)
open NonprincipalTaylorWeightBounds (weight)
open RationalArgmin (rationalLE transitive)
open RationalCubeMidpoint (fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gainNumAt (f : ℕ) (N Q : PTm n) : PTm n := gainNumeratorAt f Q (meshLength N Q)
def gainDenAt (f : ℕ) (N Q : PTm n) : PTm n := gainDenominatorAt f Q (meshLength N Q)

private theorem gain_positive_at (f : ℕ) (N Q : PTm n) : Γ ⊢[PRAAx] le one (gainDenAt f N Q) :=
  stride_positive_at f _ _ (le_add_left one _)

private theorem factorial_order_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    rationalLE (fstT (coefficient (scaledLogAt f N Q a) j))
      (fraction (pw N (succ a)*gainNumAt f N Q) (gainDenAt f N Q)) :=
  transitive (GaussianPositiveExponentialTermBound.original_term_le _ j j
    (scaled_log_positive_at f N Q a hN) (le_refl _)) (scaled_mesh_scalar_sum_order_at f N Q a j hN hQ)

private theorem factorial_bound_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    bounded (coefficient (scaledLogAt f N Q a) j) (pw N (succ a)*gainNumAt f N Q) (gainDenAt f N Q) :=
  (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _ (coefficient_canonical _ _)
    (positive_coefficient _ _ (scaled_log_positive_at f N Q a hN)) (gain_positive_at f N Q)).iffMpr
    (factorial_order_at f N Q a j hN hQ)

private theorem factorial_distance_succ_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    distanceBounded (coefficient (scaledLogAt f (succ N) Q a) (succ j)) (coefficient (scaledLogAt f N Q a) (succ j))
      (succ a*(pw (succ N) (succ a)*gainNumAt f (succ N) Q)) (N*gainDenAt f (succ N) Q) := by
  let H := commonJumpAt f N Q a
  let D := commonDenominatorAt f N Q
  let P := pw (succ N) (succ a)*gainNumAt f (succ N) Q
  let E := gainDenAt f (succ N) Q
  have hD := common_denominator_positive_at (Γ := Γ) f N Q
  have hE : Γ ⊢[PRAAx] le one E := gain_positive_at f _ _
  have rep := scaled_log_common_representations_at f N Q a hN
  have hd := coefficient_distance_of_order _ _ _ H D j P E (qmul_canonical _ _) (qmul_canonical _ _)
    hD hE rep.andE₁ rep.andE₂
    (factorial_order_at f (succ N) Q a j (Common.one_le_succ N) hQ)
  have pay : Γ ⊢[PRAAx] le ((H*P)*(N*E)) ((succ a*P)*(D*E)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (P*E) (scaled_log_increment_bound_at f N Q a hQ))
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hE) (positive_product _ _ hN hE) pay hd

private theorem factorial_distance_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    distanceBounded (coefficient (scaledLogAt f (succ N) Q a) j) (coefficient (scaledLogAt f N Q a) j)
      (succ a*(pw (succ N) (succ a)*gainNumAt f (succ N) Q)) (N*gainDenAt f (succ N) Q) := by
  refine .orE (lt_or_eq_of_le (zero_le j)) ?_ ?_
  · have e : lt zero j :: Γ ⊢[PRAAx] j ≐ succ (pred j) := Common.pos_of_one_le Prf.hyp0
    exact distance_congr (coefficient_congr (.eqRefl _) e.eqSymm)
      (coefficient_congr (.eqRefl _) e.eqSymm) (.eqRefl _) (.eqRefl _)
      (factorial_distance_succ_at f N Q a (pred j) hN.wk hQ.wk)
  · exact distance_radius_mono_same
      (positive_product _ _ hN.wk (gain_positive_at f _ _)) (zero_le _)
      (distance_congr ((coefficient_zero _).eqSymm.eqTrans (coefficient_congr (.eqRefl _) Prf.hyp0))
        ((coefficient_zero _).eqSymm.eqTrans (coefficient_congr (.eqRefl _) Prf.hyp0)) (.eqRefl _) (.eqRefl _)
        (distance_refl_zero qone _ (positive_product _ _ hN.wk (gain_positive_at f _ _))))

private def inverseAnchor (N a : PTm n) : PTm n := ofGaussian oneCode (pw N (succ a))

/-- Changing only the reciprocal integral anchor power costs at most
the exponent times the reciprocal anchor power divided by N+1. -/
theorem inverse_anchor_distance (N a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (inverseAnchor N a) (inverseAnchor (succ N) a)
      (succ a) (pw N (succ a)*succ N) := by
  let U := pw N (succ a)
  let V := pw (succ N) (succ a)
  let G := gd (succ N) N (succ a)
  have hU := power_positive N (succ a) hN
  have hV := power_positive (Γ := Γ) (succ N) (succ a) (Common.one_le_succ N)
  have hUV := positive_product _ _ hU hV
  have hu := represents_rescale _ _ U V (ofGaussian_represents oneCode U hU)
  have hv := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm V U)
    (represents_rescale _ _ V U (ofGaussian_represents oneCode V hV))
  have delta : Γ ⊢[PRAAx] V ≐ U+G := by
    dsimp only [U,V,G]
    ipra_lc natEq (power_diff (Γ := Γ) (succ N) N (succ a))
  have val : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub (scale V oneCode) (scale U oneCode))
      (radiusNumerator G) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [GaussianRootAlgebra.re_sub,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,
        radiusNumerator,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
      ipra_lc natEq delta
    · simp only [GaussianRootAlgebra.im_sub,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.im_one,
        radiusNumerator,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      all_goals ring
  have rep := represents_congr (.eqRefl _) val (.eqRefl _)
    (qsub_represents (inverseAnchor N a) (inverseAnchor (succ N) a) _ _ _ hUV hu hv)
  have near := bounded_of_same_denominator hUV rep
    (le_congr (radius_numerator_norm G).eqSymm (.eqRefl _) (le_refl (G*G)))
  have pay : Γ ⊢[PRAAx] le (G*(U*succ N)) (succ a*(U*V)) :=
    le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] ((succ a*pw (succ N) a)*(U*succ N)) ≐
        succ a*(U*(pw (succ N) a*succ N))).eqTrans (congrMul (.eqRefl _)
          (congrMul (.eqRefl _) (pw_succ (succ N) a).eqSymm)))
      (mul_le_mul_right (U*succ N) (gd_le a (le_refl (succ N)) (le_succ_self N)))
  exact bounded_radius_mono _ _ _ _ _ hUV (positive_product _ _ hU (Common.one_le_succ N)) pay near

private theorem inverse_anchor_bound (N a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (inverseAnchor N a) one (pw N (succ a)) :=
  GaussianRationalDivisionByNatural.inverse_bound _ (power_positive _ _ hN)

/-- Both contributions to the unsigned weight variation retain their
respective mesh residual factors. -/
theorem radial_weight_distance_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    distanceBounded (NonprincipalOuterMeshExponential.radialWeightAt f N Q a j)
      (NonprincipalOuterMeshExponential.radialWeightAt f (succ N) Q a j)
      (succ a*(gainNumAt f N Q*gainDenAt f (succ N) Q+gainNumAt f (succ N) Q*gainDenAt f N Q))
      (N*gainDenAt f N Q*gainDenAt f (succ N) Q) := by
  let U := pw N (succ a)
  let V := pw (succ N) (succ a)
  let P := gainNumAt f N Q
  let D := gainDenAt f N Q
  let P' := gainNumAt f (succ N) Q
  let D' := gainDenAt f (succ N) Q
  let x := coefficient (scaledLogAt f N Q a) j
  let y := coefficient (scaledLogAt f (succ N) Q a) j
  let r := inverseAnchor N a
  let s := inverseAnchor (succ N) a
  have hd : Γ ⊢[PRAAx] le one D := gain_positive_at f _ _
  have hd' : Γ ⊢[PRAAx] le one D' := gain_positive_at f _ _
  have hNd := positive_product _ _ hN hd
  have hNd' := positive_product _ _ hN hd'
  have hU := power_positive N (succ a) hN
  have hV := power_positive (Γ := Γ) (succ N) (succ a) (Common.one_le_succ N)
  have raw1 := bounded_product _ _ _ _ _ _ (positive_product _ _ hU (Common.one_le_succ N)) hd
    (inverse_anchor_distance N a hN) (factorial_bound_at f N Q a j hN hQ)
  have term1 : Γ ⊢[PRAAx] bounded (qmul (qsub r s) x) (succ a*P) (N*D) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ hU (Common.one_le_succ N)) hd) hNd
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (succ a*P*U*D) (le_succ_self N))) raw1
  have reverse := distance_symmetric _ _ _ _ hNd' (factorial_distance_at f N Q a j hN hQ)
  have raw2 := bounded_product _ _ _ _ _ _ hV hNd' (inverse_anchor_bound (succ N) a (Common.one_le_succ N)) reverse
  have term2 : Γ ⊢[PRAAx] bounded (qmul s (qsub x y)) (succ a*P') (N*D') :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hV hNd') hNd'
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl (succ a*P'*(N*D')*V))) raw2
  have total := bounded_sum _ _ _ _ _ _ hNd hNd' term1 term2
  have budget : Γ ⊢[PRAAx] bounded (qadd (qmul (qsub r s) x) (qmul s (qsub x y)))
      (succ a*(P*D'+P'*D)) (N*D*D') :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hNd hNd') (positive_product _ _ hNd hd')
      (le_congr (by ipra_ring) (.eqRefl _) (le_refl (succ a*(P*D'+P'*D)*(N*D*(N*D'))))) total
  exact bound_congr (product_difference r s x y).eqSymm (.eqRefl _) (.eqRefl _) budget

/-- Consecutive original signed weights at the report outer scale,
with the degree open and a contribution from each residual factor. -/
theorem literal_scaled_weight_distance_at (f : ℕ) (p N a j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScaleAt (num f) a
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (succ a) j N)) (qmul (power z j) (weight p (succ a) j (succ N)))
      (succ a*(gainNumAt f N Q*gainDenAt f (succ N) Q+gainNumAt f (succ N) Q*gainDenAt f N Q))
      (N*gainDenAt f N Q*gainDenAt f (succ N) Q) := by
  let Q := GammaEulerConstantName.mesh p
  exact scaled_weight_distance p (succ a) j N (succ N) (outerScaleAt (num f) a) _ _ hN (Common.one_le_succ N)
    (positive_product _ _ (positive_product _ _ hN (gain_positive_at f N Q)) (gain_positive_at f (succ N) Q))
    (radial_weight_distance_at f N Q a j hN (GammaEulerConstantName.mesh_positive p))

def gainNum (N Q : PTm n) : PTm n := gainNumerator Q (meshLength N Q)
def gainDen (N Q : PTm n) : PTm n := gainDenominator Q (meshLength N Q)

theorem radial_weight_distance (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    distanceBounded (NonprincipalOuterMeshExponential.radialWeight N Q a j)
      (NonprincipalOuterMeshExponential.radialWeight (succ N) Q a j)
      (succ a*(gainNum N Q*gainDen (succ N) Q+gainNum (succ N) Q*gainDen N Q))
      (N*gainDen N Q*gainDen (succ N) Q) :=
  radial_weight_distance_at 127 N Q a j hN hQ

theorem literal_scaled_weight_distance (p N a j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScale a
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (succ a) j N)) (qmul (power z j) (weight p (succ a) j (succ N)))
      (succ a*(gainNum N Q*gainDen (succ N) Q+gainNum (succ N) Q*gainDen N Q))
      (N*gainDen N Q*gainDen (succ N) Q) :=
  literal_scaled_weight_distance_at 127 p N a j hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorVariation
