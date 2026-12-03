import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalTaylorBoundaryWeight
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalTaylorHarmonicIncrement

/-! The harmonic linear term in the pole correction pays an extra
factor of the row index after restoring its anchor reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product power)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalHorner (qzero)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient)
open PrincipalTaylorHarmonicIncrement (input)
open PrincipalTaylorBoundaryWeight (bareBoundary anchor_boundary)
open NonprincipalOuterLogIncrement (increment increment_against_inverse)
open NonprincipalOuterTaylorVariation (inverse_anchor_distance)
open NonprincipalTaylorWideWeight (radiusNumerator contract_scaled_distance)
open NonprincipalOuterGainDrop (numerator denominator denominator_positive drop_payment dropNumerator dropDenominator drop_den_positive)
open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalTaylorWeightBounds (weight)
open QuarticTaylorCoefficientProgram (negativeLog)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedCoefficient (p A z N j : PTm n) : PTm n :=
  qmul (radiusPoint one (pw N A)) (coefficient (input p z N) j)

theorem weighted_coefficient_at (p A z N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weightedCoefficient p A z N j ≐ qmul (power z j) (weight p A j N) := by
  let F := radiusPoint one (pw N A)
  let G := inverseFactorial j
  let U := power (negativeLog p N) j
  let Z := power z j
  have join : Γ ⊢[PRAAx] qmul F G ≐ radiusPoint one (pw N A*fact j) :=
    (radius_multiply one (pw N A) one (fact j) (pw_one_le hN A) (factorial_positive j)).eqTrans
      (radius_congr (one_mul one) (.eqRefl _))
  have start : Γ ⊢[PRAAx] weightedCoefficient p A z N j ≐ qmul (qmul F G) (qmul U Z) :=
    (qmul_congr (.eqRefl F) (qmul_congr (.eqRefl G) (power_product (negativeLog p N) z j))).eqTrans
      (qmul_associative _ _ _).eqSymm
  exact start.eqTrans ((qmul_congr join (qmul_commutative _ _)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
      (qmul_associative _ _ _))))

theorem coefficient_gain (p a z N j : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128))
    (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    Γ ⊢[PRAAx] bounded (weightedCoefficient p (succ a) z N j) (numerator Q N) (denominator Q N) := by
  let Q := GammaEulerConstantName.mesh p
  let O := outerScale a
  let W := weight p (succ a) j N
  let X := qmul (power z j) W
  let G := numerator Q N
  let D := denominator Q N
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive Q N
  have cap : Γ ⊢[PRAAx] bounded (qmul (power O j) W) G D :=
    NonprincipalOuterTaylorWeight.literal_scaled_weight_bound p a j N hN
  have native := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hd).iffMpr cap
  have original : Γ ⊢[PRAAx] distanceBounded (qmul (power O j) W) (qmul (power O j) qzero) G D :=
    distance_congr (.eqRefl _) (qmul_zero_right _).eqSymm (.eqRefl _) (.eqRefl _) native
  have small := contract_scaled_distance a j z W qzero G D hc hz hd original
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hd).iffMp
    (distance_congr (weighted_coefficient_at p (succ a) z N j hN).eqSymm
      (qmul_zero_right _) (.eqRefl _) (.eqRefl _) small)

/-- The exact positive numerical residual converts any weighted row
error with one extra factor of the index into a telescoping drop. -/
theorem gain_paid_by_drop (Q N C x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] bounded x (C*numerator Q N) (succ N*denominator Q N)) :
    Γ ⊢[PRAAx] bounded x (num 257*C*dropNumerator Q N) (dropDenominator Q N) := by
  let D := denominator Q N
  let E := denominator Q (succ N)
  let G := numerator Q N
  let R := dropNumerator Q N
  let F := dropDenominator Q N
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive Q N
  have split : Γ ⊢[PRAAx] F ≐ D*E := .eqRefl _
  have drop : Γ ⊢[PRAAx] le (G*E) (num 257*succ N*R) :=
    le_trans (drop_payment Q N hQ hN) (mul_le_mul_right R (mul_le_mul_left (num 257) (le_succ_self N)))
  have pay : Γ ⊢[PRAAx] le ((C*G)*F) ((num 257*C*R)*(succ N*D)) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] (C*D)*(G*E) ≐ (C*G)*(D*E)).eqTrans
        (congrMul (.eqRefl _) split.eqSymm))
      (by ipra_ring) (mul_le_mul_left (C*D) drop)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product _ _ (Common.one_le_succ N) hd) (drop_den_positive Q N) pay hx

/-- Moving the reciprocal anchor and replacing the harmonic rectangle
by its first-order value share one extra inverse factor of the row. -/
theorem harmonic_linear_error (N Q i : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hQ : Γ ⊢[PRAAx] le one Q) :
    let A := succ (succ i)
    Γ ⊢[PRAAx] distanceBounded (radiusPoint one (pw N A))
      (qmul (bareBoundary A (succ N)) (increment N Q)) A (succ N*pw N A) := by
  let m := succ i
  let A := succ m
  let Y := succ N
  let X := pw N m
  let B := Y*pw N A
  let r := radiusPoint one N
  let b := bareBoundary A Y
  have hY : Γ ⊢[PRAAx] le one Y := Common.one_le_succ N
  have hX := pw_one_le hN m
  have hB := positive_product _ _ hY (pw_one_le hN A)
  have boundary := inverse_anchor_distance N i hN
  have times := distance_mul_left hN (positive_product _ _ hX hY) (radius_bounded one N hN) boundary
  have readN : Γ ⊢[PRAAx] qmul r (radiusPoint one X) ≐ radiusPoint one (pw N A) :=
    (radius_multiply one N one X hN hX).eqTrans
      (radius_congr (one_mul _) ((mul_comm _ _).eqTrans (pw_succ N m).eqSymm))
  have readY : Γ ⊢[PRAAx] qmul r (radiusPoint one (pw Y m)) ≐ qmul b r :=
    (qmul_commutative _ _).eqTrans (qmul_congr (anchor_boundary Y i hY).eqSymm (.eqRefl _))
  have den₁ : Γ ⊢[PRAAx] N*(X*Y) ≐ B :=
    (by ipra_ring : Γ ⊢[PRAAx] N*(X*Y) ≐ Y*(X*N)).eqTrans
      (congrMul (.eqRefl _) (pw_succ N m).eqSymm)
  have first := distance_congr readN readY (one_mul m) den₁ times
  have bcap : Γ ⊢[PRAAx] bounded b one X :=
    bound_congr (anchor_boundary Y i hY).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono_den hX (pw_le_pw m (le_succ_self N))
        (radius_bounded one (pw Y m) (pw_one_le hY m)))
  have near := distance_mul_left hX (positive_product _ _ hN hY) bcap (increment_against_inverse N Q hN hQ)
  have den₂ : Γ ⊢[PRAAx] X*(N*Y) ≐ B :=
    (by ipra_ring : Γ ⊢[PRAAx] X*(N*Y) ≐ Y*(X*N)).eqTrans
      (congrMul (.eqRefl _) (pw_succ N m).eqSymm)
  have second := distance_congr (.eqRefl _) (.eqRefl _) (one_mul one) den₂ near
  exact distance_congr (.eqRefl _) (.eqRefl _) (succ_eq_add_one m).eqSymm (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hB first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleLinear
