import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialTelescope

/-! # A primitive-recursive clock paying the full radial endpoint error -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open CountedDiskMercatorCell (degree quadraticConstant)
open CountedDiskMercatorLogCell (realTwice logError comparisonError comparisonDen)
open CountedDiskMercatorRadialTelescope (logSample original_endpoint_difference)
open GaussianFiniteLogarithmPolynomial (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def quadraticBudget (D k : PTm n) : PTm n :=
  let R := (D*D)*num 4
  two*(R*R)+D*D+two*quadraticConstant D k

def meshCount (D k : PTm n) : PTm n := unit k*(one+quadraticBudget D k)
def observationStage (D k : PTm n) : PTm n := k+num 6*meshCount D k

ipra_subst quadraticBudget
ipra_subst meshCount
ipra_subst observationStage

theorem mesh_positive (D k : PTm n) : Γ ⊢[PRAAx] le one (meshCount D k) :=
  positive_product _ _ (unit_positive _) (le_add_right _ _)

theorem endpoint_budget (D k : PTm n) :
    let M := meshCount D k
    let p := observationStage D k
    Γ ⊢[PRAAx] le ((M*comparisonError D k p one M)*unit k) (num 4*comparisonDen M k p) := by
  let M := meshCount D k
  let X := num 6*M
  let p := observationStage D k
  let Q := quadraticBudget D k
  let T := unit k
  let U := unit p
  let J := U*U
  have mesh : Γ ⊢[PRAAx] le (Q*T) M :=
    le_of_eq_add (d := T) (show Γ ⊢[PRAAx] M ≐ Q*T+T by unfold M meshCount T Q; ipra_ring)
  have large : Γ ⊢[PRAAx] le X (unit X) :=
    le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow X)
  have clock : Γ ⊢[PRAAx] le (X*T) U :=
    le_congr (mul_comm _ _) (show Γ ⊢[PRAAx] unit k*unit X ≐ U from (pw_add two k X).eqSymm)
      (mul_le_mul_left T large)
  have expand : Γ ⊢[PRAAx] comparisonError D k p one M ≐
      Q*T*J+two*M*J+X*M*U*T := by
    unfold comparisonError logError GaussianPositiveRationalLogarithmSignedIncrement.budget
      Q quadraticBudget J T U X
    ipra_ring
  have clears : Γ ⊢[PRAAx] le ((Q*T*J+two*M*J+X*M*U*T)*M*T) (num 4*(M*M*J*T)) := by
    dsimp only [J]
    ipra_le 𝔞((U*U)*M*T)*sl mesh + 𝔞(M*M*U*T)*sl clock
  exact le_congr (show Γ ⊢[PRAAx] (Q*T*J+two*M*J+X*M*U*T)*M*T ≐
      (M*comparisonError D k p one M)*T by
    exact (congrMul (congrMul expand.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
    (show Γ ⊢[PRAAx] num 4*(M*M*J*T) ≐ num 4*comparisonDen M k p by
      exact .eqRefl _) clears

/-- At the computed mesh size and scalar log observation stage, the exact
original endpoint comparison has the stated dyadic accuracy in iPRA. -/
theorem paid_original_endpoint (w D k : PTm n) (hD : Γ ⊢[PRAAx] le two D)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (pred D) D) :
    let p := observationStage D k
    Γ ⊢[PRAAx] distanceBounded
      (qsub (logSample p (qadd qone w)) (logSample p qone))
      (qsub (realTwice (value (degree D k) w)) (realTwice (value (degree D k) qzero)))
      (num 4) (unit k) := by
  let M := meshCount D k
  let p := observationStage D k
  have hM := mesh_positive (Γ := Γ) D k
  have den : Γ ⊢[PRAAx] le one (comparisonDen M k p) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hM hM)
      (positive_product _ _ (unit_positive p) (unit_positive p))) (unit_positive k)
  exact distance_radius_mono _ _ _ _ _ _ den (unit_positive _) (endpoint_budget D k)
    (original_endpoint_difference w M D k p hM hD hw hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialBudget
