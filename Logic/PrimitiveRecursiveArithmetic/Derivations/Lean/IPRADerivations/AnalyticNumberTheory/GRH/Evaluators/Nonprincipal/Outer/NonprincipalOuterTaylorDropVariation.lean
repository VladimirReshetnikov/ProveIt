import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDrop
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorVariation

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
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterGainDrop
  (dropDenominator dropNumerator numeratorAt denominatorAt cross_decreases_at dropDenominatorAt dropNumeratorAt
    drop_den_positive_at drop_payment_at)
open NonprincipalOuterTaylorVariation (literal_scaled_weight_distance_at)
open NonprincipalOuterGainDyadicRate (blockWidth)
open NonprincipalTaylorWeightBounds (weight subst_weight)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Uniformly in degree, the exact residual decrease pays the original
signed Taylor weight variation at the outer radius. -/
theorem literal_scaled_weight_drop_distance_at (f : ℕ) (p N a j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScaleAt (num f) a
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (succ a) j N)) (qmul (power z j) (weight p (succ a) j (succ N)))
      ((two*blockWidth f)*succ a*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  let Q := GammaEulerConstantName.mesh p
  let x := numeratorAt f Q (succ N)*denominatorAt f Q N
  let y := numeratorAt f Q N*denominatorAt f Q (succ N)
  let D := dropDenominatorAt f Q N
  let G := dropNumeratorAt f Q N
  have hQ := GammaEulerConstantName.mesh_positive (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D := drop_den_positive_at f Q N
  have hpay := drop_payment_at f Q N hQ hN
  have loss : Γ ⊢[PRAAx] le (y+x) ((two*blockWidth f)*N*G) :=
    le_congr (.eqRefl _) (by change Γ ⊢[PRAAx] (succ (two*succ (num f))*N*G)+(succ (two*succ (num f))*N*G) ≐ two*succ (two*succ (num f))*N*G; ipra_ring)
      (add_le_add₂ hpay (le_trans (cross_decreases_at f Q N hQ hN) hpay))
  have payment : Γ ⊢[PRAAx] le ((succ a*(y+x))*D) (((two*blockWidth f)*succ a*G)*(N*D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (succ a*D) loss)
  have oldD : Γ ⊢[PRAAx] le one (N*denominatorAt f Q N*denominatorAt f Q (succ N)) :=
    le_congr (.eqRefl _) (by unfold D dropDenominatorAt; ipra_ring) (positive_product _ _ hN hD)
  have exact_cross : Γ ⊢[PRAAx] le ((succ a*(y+x))*D)
      (((two*blockWidth f)*succ a*G)*(N*denominatorAt f Q N*denominatorAt f Q (succ N))) :=
    le_congr (.eqRefl _) (by unfold D dropDenominatorAt; ipra_ring) payment
  exact distance_radius_mono _ _ _ _ _ _ oldD hD exact_cross (literal_scaled_weight_distance_at f p N a j hN)

/-- The report anchor uses precisely the rational scale anchor minus
1/128 and its original integral time denominatorAt f. -/
theorem report_scaled_weight_drop_distance_at (f : ℕ) (p N J j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScaleAt (num f) (pred (anchor J))
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (anchor J) j N)) (qmul (power z j) (weight p (anchor J) j (succ N)))
      ((two*blockWidth f)*anchor J*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  have e := Common.pos_of_one_le (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J)
  have weight_eq (u : PTm n) : Γ ⊢[PRAAx] weight p (succ (pred (anchor J))) j u ≐ weight p (anchor J) j u := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,e.eqSymm,.eqRefl j,.eqRefl u]
  exact distance_congr (qmul_congr (.eqRefl _) (weight_eq N))
    (qmul_congr (.eqRefl _) (weight_eq (succ N)))
    (congrMul (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _)) (.eqRefl _)
    (literal_scaled_weight_drop_distance_at f p N (pred (anchor J)) j hN)

theorem literal_scaled_weight_drop_distance (p N a j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScale a
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (succ a) j N)) (qmul (power z j) (weight p (succ a) j (succ N)))
      (num 514*succ a*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := GammaEulerConstantName.mesh p
  have factor : Γ ⊢[PRAAx] two*blockWidth 127 ≐ (num 514 : PTm n) := by
    change Γ ⊢[PRAAx] two*succ (two*succ (num 127)) ≐ num 514
    ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (congrMul factor (.eqRefl _)) (.eqRefl _))
    (.eqRefl _) (literal_scaled_weight_drop_distance_at 127 p N a j hN)

theorem report_scaled_weight_drop_distance (p N J j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let z := outerScale (pred (anchor J))
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p (anchor J) j N)) (qmul (power z j) (weight p (anchor J) j (succ N)))
      (num 514*anchor J*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := GammaEulerConstantName.mesh p
  have factor : Γ ⊢[PRAAx] two*blockWidth 127 ≐ (num 514 : PTm n) := by
    change Γ ⊢[PRAAx] two*succ (two*succ (num 127)) ≐ num 514
    ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (congrMul factor (.eqRefl _)) (.eqRefl _))
    (.eqRefl _) (report_scaled_weight_drop_distance_at 127 p N J j hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorDropVariation
