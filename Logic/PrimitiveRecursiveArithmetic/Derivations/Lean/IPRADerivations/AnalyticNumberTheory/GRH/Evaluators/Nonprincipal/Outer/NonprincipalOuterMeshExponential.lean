import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterExponentialTelescope
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound

import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural

/-!
# Applying the outer-radius telescope to the original log clock

The mesh horizon is the one used by the original coefficient sampler.
Dividing by the integral anchor power cancels the telescoping factor,
leaving only the computable product of fractional gains.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterMeshExponential

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianPositiveRealArithmetic (positive positive_embed positive_multiply sign)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical)
open NonprincipalHarmonicExponentialBound (mesh_log_positive prefix_at_mesh)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterExponentialTelescope
  (gainNumerator gainDenominator gainNumeratorAt gainDenominatorAt prefix_scaled_scalar_sum_order_at stride_positive_at)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalCubeMidpoint (fraction fraction_negative_zero fraction_represents)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual number of reciprocal increments in the scheduled mesh. -/
def meshLength (N Q : PTm n) : PTm n := monus (Q*N) Q

/-- The literal mesh logarithm scaled by the fractional outer radius. -/
def scaledLogAt (f : ℕ) (N Q a : PTm n) : PTm n :=
  qmul (outerScaleAt (num f) a) (embed (GammaMeshRobinLogBridge.harmonicLog N Q))

private theorem gain_den_positive_at (f : ℕ) (Q k : PTm n) : Γ ⊢[PRAAx] le one (gainDenominatorAt f Q k) :=
  stride_positive_at f _ _ (le_add_left one _)

private theorem mesh_length (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Q+meshLength N Q ≐ Q*N :=
  (eq_add_of_le (le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN))).eqSymm

private theorem mesh_budget_at (f : ℕ) (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := meshLength N Q
    Γ ⊢[PRAAx]
      fraction (pw (Q+k) a*(Q+k)*gainNumeratorAt f Q k) (pw Q a*Q*gainDenominatorAt f Q k) ≐
      fraction (pw N (succ a)*gainNumeratorAt f Q k) (gainDenominatorAt f Q k) := by
  let k := meshLength N Q
  let P := gainNumeratorAt f Q k
  let D := gainDenominatorAt f Q k
  have hd := gain_den_positive_at (Γ := Γ) f Q k
  have hDen : Γ ⊢[PRAAx] le one (pw Q a*Q*D) :=
    positive_product _ _ (positive_product _ _ (GaussianFactorBudget.power_positive Q a hQ) hQ) hd
  have hn : Γ ⊢[PRAAx] pw (Q+k) a ≐ pw Q a*pw N a :=
    (congrAp2 powF (.eqRefl a) (mesh_length N Q hN)).eqTrans (pw_mul_bases Q N a)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hDen)
    (RationalNormalForm.normalize_well_formed _ _ hd)
    (fraction_represents _ _ hDen) (fraction_represents _ _ hd) hDen hd
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_mul,map_mul]
  rw [natEq hn,natEq (mesh_length N Q hN),natEq (pw_succ (Γ := Γ) N a)]
  ipra_simps
  ring

theorem scaled_log_positive_at (f : ℕ) (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positive (scaledLogAt f N Q a) := by
  have hS : Γ ⊢[PRAAx] positive (outerScaleAt (num f) a) :=
    positive_embed _ (le_congr (fraction_negative_zero _ _).eqSymm (.eqRefl _) (zero_le _))
  exact positive_multiply _ _ hS (mesh_log_positive N Q hN)

/-- The full finite exponential at the outer-scaled scheduled mesh
logarithm retains the explicit fractional gain. -/
theorem scaled_mesh_scalar_sum_order_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := meshLength N Q
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum (scaledLogAt f N Q a) j))
      (fraction (pw N (succ a)*gainNumeratorAt f Q k) (gainDenominatorAt f Q k)) := by
  let k := meshLength N Q
  have h := prefix_scaled_scalar_sum_order_at f Q (Q*N) a j k hQ
    (le_congr (mesh_length N Q hN).eqSymm (.eqRefl _) (le_refl _))
  have input := qmul_congr (.eqRefl (outerScaleAt (num f) a)) (prefix_at_mesh N Q hN)
  have left := congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ j)) input)
  exact rationalLE_congr left (mesh_budget_at f N Q a hN hQ) h

/-- One positive Taylor weight at the literal outer-scaled mesh log,
before applying the sign of the logarithm or the character row. -/
def radialWeightAt (f : ℕ) (N Q a j : PTm n) : PTm n :=
  qmul (ofGaussian oneCode (pw N (succ a))) (coefficient (scaledLogAt f N Q a) j)

theorem radial_weight_bound_at (f : ℕ) (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := meshLength N Q
    Γ ⊢[PRAAx] bounded (radialWeightAt f N Q a j) (gainNumeratorAt f Q k) (gainDenominatorAt f Q k) := by
  let k := meshLength N Q
  let P := gainNumeratorAt f Q k
  let D := gainDenominatorAt f Q k
  let H := scaledLogAt f N Q a
  let W := pw N (succ a)
  have hw := GaussianFactorBudget.power_positive N (succ a) hN
  have hd := gain_den_positive_at (Γ := Γ) f Q k
  have hp := scaled_log_positive_at f N Q a hN
  have ho := transitive (GaussianPositiveExponentialTermBound.original_term_le H j j hp (le_refl _))
    (scaled_mesh_scalar_sum_order_at f N Q a j hN hQ)
  have hc : Γ ⊢[PRAAx] bounded (coefficient H j) (W*P) D :=
    (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _ (coefficient_canonical H j)
      (positive_coefficient H j hp) hd).iffMpr ho
  have fine := GaussianRationalDivisionByNatural.division_bound _ (W*P) D W hw hd hc
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (positive_product _ _ hw hd) hd (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) fine

def scaledLog (N Q a : PTm n) : PTm n := scaledLogAt 127 N Q a

theorem scaled_log_positive (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positive (scaledLog N Q a) := scaled_log_positive_at 127 N Q a hN

theorem scaled_mesh_scalar_sum_order (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := meshLength N Q
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum (scaledLog N Q a) j))
      (fraction (pw N (succ a)*gainNumerator Q k) (gainDenominator Q k)) :=
  scaled_mesh_scalar_sum_order_at 127 N Q a j hN hQ

def radialWeight (N Q a j : PTm n) : PTm n := radialWeightAt 127 N Q a j

theorem radial_weight_bound (N Q a j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := meshLength N Q
    Γ ⊢[PRAAx] bounded (radialWeight N Q a j) (gainNumerator Q k) (gainDenominator Q k) :=
  radial_weight_bound_at 127 N Q a j hN hQ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterMeshExponential
