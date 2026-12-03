import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterGainDrop
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorVariation

/-!
# Paying outer-scaled weight variation by the residual decrease

The two consecutive-index contributions are bounded by the residual
at the smaller index. The exact residual decrease pays both at every
degree with the same numerical factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorDropVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalOuterGainDrop
  (numerator denominator cross_decreases dropDenominator dropNumerator drop_den_positive drop_payment)
open NonprincipalOuterTaylorVariation (literal_scaled_weight_distance)
open NonprincipalTaylorWeightBounds (weight subst_weight)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Uniformly in degree, the exact residual decrease pays the original
signed Taylor weight variation at the outer radius. -/
theorem literal_scaled_weight_drop_distance (p N a j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScale a
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (succ a) j N)) (qmul (power z j) (weight p (succ a) j (succ N)))
      (num 514*succ a*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := GammaEulerConstantName.mesh p
  let x := numerator Q (succ N)*denominator Q N
  let y := numerator Q N*denominator Q (succ N)
  let D := dropDenominator Q N
  let G := dropNumerator Q N
  have hQ := GammaEulerConstantName.mesh_positive (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D := drop_den_positive Q N
  have hpay := drop_payment Q N hQ hN
  have loss : Γ ⊢[PRAAx] le (y+x) (num 514*N*G) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ hpay (le_trans (cross_decreases Q N hQ hN) hpay))
  have payment : Γ ⊢[PRAAx] le ((succ a*(y+x))*D) ((num 514*succ a*G)*(N*D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (succ a*D) loss)
  have oldD : Γ ⊢[PRAAx] le one (N*denominator Q N*denominator Q (succ N)) :=
    le_congr (.eqRefl _) (by unfold D dropDenominator; ipra_ring) (positive_product _ _ hN hD)
  have exact_cross : Γ ⊢[PRAAx] le ((succ a*(y+x))*D)
      ((num 514*succ a*G)*(N*denominator Q N*denominator Q (succ N))) :=
    le_congr (.eqRefl _) (by unfold D dropDenominator; ipra_ring) payment
  exact distance_radius_mono _ _ _ _ _ _ oldD hD exact_cross (literal_scaled_weight_distance p N a j hN)

/-- The report anchor uses precisely the rational scale anchor minus
1/128 and its original integral time denominator. -/
theorem report_scaled_weight_drop_distance (p N J j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScale (pred (anchor J))
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (anchor J) j N)) (qmul (power z j) (weight p (anchor J) j (succ N)))
      (num 514*anchor J*dropNumerator Q N) (dropDenominator Q N) := by
  have e := Common.pos_of_one_le (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J)
  have weight_eq (u : PTm n) : Γ ⊢[PRAAx] weight p (succ (pred (anchor J))) j u ≐ weight p (anchor J) j u := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,e.eqSymm,.eqRefl j,.eqRefl u]
  exact distance_congr (qmul_congr (.eqRefl _) (weight_eq N))
    (qmul_congr (.eqRefl _) (weight_eq (succ N)))
    (congrMul (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _)) (.eqRefl _)
    (literal_scaled_weight_drop_distance p N (pred (anchor J)) j hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorDropVariation
