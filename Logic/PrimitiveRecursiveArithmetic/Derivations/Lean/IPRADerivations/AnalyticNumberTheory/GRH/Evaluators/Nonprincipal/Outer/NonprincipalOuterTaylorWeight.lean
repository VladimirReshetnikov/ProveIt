import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterMeshExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorUnitWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterAbel
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# The literal nonprincipal weight at the report outer radius

The original scheduled signed weight inherits the bound for the
positive radial coefficient. Multiplying by a retained row only
charges its already checked Gaussian radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open GaussianPeriodicSums (row_radius_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterExponentialTelescope (gainNumerator gainDenominator gainNumeratorAt gainDenominatorAt stride_positive_at)
open NonprincipalOuterMeshExponential (meshLength radial_weight_bound_at)
open NonprincipalTaylorCoefficientProgram (summand)
open NonprincipalTaylorUnitWeight (scaled_weight_bounded)
open NonprincipalTaylorWeightBounds (weight subst_weight summand_factor)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gain_den_positive_at (f : ℕ) (Q k : PTm n) : Γ ⊢[PRAAx] le one (gainDenominatorAt f Q k) :=
  stride_positive_at f _ _ (le_add_left one _)

/-- The exact signed weight at a positive integral anchor inherits
the fractional gain product at its actual log precision. -/
theorem literal_scaled_weight_bound_at (f : ℕ) (p a j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let k := meshLength N Q
    Γ ⊢[PRAAx] bounded (qmul (power (outerScaleAt (num f) a) j) (weight p (succ a) j N))
      (gainNumeratorAt f Q k) (gainDenominatorAt f Q k) := by
  let Q := GammaEulerConstantName.mesh p
  let k := meshLength N Q
  exact scaled_weight_bounded p (succ a) j N (outerScaleAt (num f) a) _ _ hN (gain_den_positive_at f Q k)
    (radial_weight_bound_at f N Q a j hN (GammaEulerConstantName.mesh_positive p))

/-- Exact report specialization: the original anchor is the integral
part of the weight denominator and the outer radius is anchor minus `1/(f+1)`. -/
theorem report_scaled_weight_bound_at (f : ℕ) (p J j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let k := meshLength N Q
    let z := outerScaleAt (num f) (pred (anchor J))
    Γ ⊢[PRAAx] bounded (qmul (power z j) (weight p (anchor J) j N))
      (gainNumeratorAt f Q k) (gainDenominatorAt f Q k) := by
  have e := Common.pos_of_one_le (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J)
  have w : Γ ⊢[PRAAx] weight p (succ (pred (anchor J))) j N ≐ weight p (anchor J) j N := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,e.eqSymm,.eqRefl j,.eqRefl N]
  exact bound_congr (qmul_congr (.eqRefl _) w) (.eqRefl _) (.eqRefl _)
    (literal_scaled_weight_bound_at f p (pred (anchor J)) j N hN)

theorem literal_scaled_weight_bound (p a j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let k := meshLength N Q
    Γ ⊢[PRAAx] bounded (qmul (power (outerScale a) j) (weight p (succ a) j N))
      (gainNumerator Q k) (gainDenominator Q k) :=
  literal_scaled_weight_bound_at 127 p a j N hN

theorem report_scaled_weight_bound (p J j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let Q := GammaEulerConstantName.mesh p
    let k := meshLength N Q
    let z := outerScale (pred (anchor J))
    Γ ⊢[PRAAx] bounded (qmul (power z j) (weight p (anchor J) j N))
      (gainNumerator Q k) (gainDenominator Q k) :=
  report_scaled_weight_bound_at 127 p J j N hN

/-- The actual retained character summand on the same outer scale
uses the same residual product and the explicit row radius 3^8. -/
theorem retained_scaled_summand_bound (q b p t J j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hN : Γ ⊢[PRAAx] le one N) :
    let T := entry (block q) b
    let C := valueTable (sndT T) q (fstT T) t
    let Q := GammaEulerConstantName.mesh p
    let k := meshLength N Q
    let z := outerScale (pred (anchor J))
    Γ ⊢[PRAAx] bounded (qmul (power z j) (summand C p q (anchor J) j N))
      (pw (num 3) (num 8)*gainNumerator Q k) (gainDenominator Q k) := by
  let T := entry (block q) b
  let C := valueTable (sndT T) q (fstT T) t
  let Q := GammaEulerConstantName.mesh p
  let k := meshLength N Q
  let z := outerScale (pred (anchor J))
  let S := entry C (rem N q)
  let W := weight p (anchor J) j N
  let P := power z j
  have rows := CorrectedCharacterAbel.retained_original_radius q b t (Common.one_le_of_pos hq) hb
  have hS : Γ ⊢[PRAAx] bounded S (pw (num 3) (num 8)) one := by
    simpa only [row_body_at] using row_radius_at rowBody _ _ _ _ (rem N q) rows (rem_lt' hq N)
  have e : Γ ⊢[PRAAx] qmul P (summand C p q (anchor J) j N) ≐ qmul S (qmul P W) :=
    (qmul_congr (.eqRefl _) (summand_factor C p q (anchor J) j N)).eqTrans
      ((qmul_associative P S W).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative P S) (.eqRefl _)).eqTrans (qmul_associative S P W)))
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left (gain_den_positive_at 127 Q k) hS (report_scaled_weight_bound p J j N hN))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorWeight
