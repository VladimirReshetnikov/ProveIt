import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeStability
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledEulerCofinality

/-! Later Taylor derivative stages agree at the actual finite comparison's clock. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterPrunedSampling (stridedComparisonCost)
open RetainedFullReportEvaluatorAgreement (comparisonCost)
open RetainedRightCofinalCosts (mul_unit_bound)
open RetainedRightScheduledEulerCofinality (reserve)
open RetainedRightStridedSchedule (mesh mesh_lower mesh_upper refinement stage)
open RetainedRightTaylorDerivativeStability (derivative scheduled_derivatives_distance)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This is the very derivative stage used by the cofinal finite
Taylor-to-Euler comparison. -/
def derivativeClock (s q J S H : PTm n) : PTm n :=
  clock (stage (reserve s q J S H))

/-- The reference stage of the finite cofinal comparison is already
late enough to approximate any two later derivative stages at the
original query to the requested dyadic unit. -/
theorem derivatives_at_later_clocks (s q o J k l S H j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (derivativeClock s q J S H) k)
    (hl : Γ ⊢[PRAAx] le (derivativeClock s q J S H) l) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k z) (derivative q o J l z) one (unit s) := by
  intro z
  let R := outerNumerator J
  let M := magnitude q J*R*R*R
  let L := reserve s q J S H
  let v := stage L
  let T := mesh S L
  let G := binaryLength q+(binaryLength H+binaryLength S)
  let C := binaryLength (comparisonCost q J H+stridedComparisonCost q H (num 16))+
    (binaryLength M+binaryLength sampleCost)
  have base : Γ ⊢[PRAAx] le (s+num 32) L := le_add_right (s+num 32) (G+C)
  have geom : Γ ⊢[PRAAx] le G L :=
    le_trans (le_add_right G C) (le_add_left (G+C) (s+num 32))
  have costs : Γ ⊢[PRAAx] le C L :=
    le_trans (le_add_left C G) (le_add_left (G+C) (s+num 32))
  have SL : Γ ⊢[PRAAx] le (binaryLength S) L :=
    le_trans (le_add_left _ _) (le_trans (le_add_left _ _) geom)
  have ML : Γ ⊢[PRAAx] le (binaryLength M) L :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) costs)
  have hM := le_trans (binary_length_correct M).andE₁ (unit_monotone ML)
  have hFast : Γ ⊢[PRAAx] le (unit (succ s)) (unit L) :=
    unit_monotone (le_trans (le_of_eq_add (d := num 31) (by ipra_ring)) base)
  have h32 : Γ ⊢[PRAAx] le (num 32) L := le_trans (le_add_left _ _) base
  have hFour : Γ ⊢[PRAAx] le (num 4) (unit L) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_refl (num 4)))
      (unit_monotone (le_trans (le_of_eq_add (d := num 30) (by ipra_ring)) h32))
  have hTwo : Γ ⊢[PRAAx] le two (unit L) :=
    le_trans (le_of_eq_add (d := two) (by ipra_ring)) hFour
  have sampleCostPaid : Γ ⊢[PRAAx] le (num 4*T*unit (succ s)) (unit v) := by
    have fixed : Γ ⊢[PRAAx] le (num 4*T) (unit (num 6*L)) :=
      mul_unit_bound hFour (mesh_upper S L SL) (by ipra_ring)
    have paid : Γ ⊢[PRAAx] le (num 4*T*unit (succ s)) (unit (num 7*L)) :=
      mul_unit_bound fixed hFast (by ipra_ring)
    exact le_trans paid (unit_monotone (le_of_eq_add (d := L) (by dsimp only [v,stage]; ipra_ring)))
  have meshCostPaid : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) T := by
    have fixed : Γ ⊢[PRAAx] le (M+M) (unit (num 2*L)) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_unit_bound hTwo hM (by ipra_ring))
    have paid : Γ ⊢[PRAAx] le ((M+M)*unit (succ s)) (unit (num 3*L)) :=
      mul_unit_bound fixed hFast (by ipra_ring)
    exact le_trans paid
      (le_trans (unit_monotone (le_of_eq_add (d := L) (by ipra_ring))) (mesh_lower S L hS))
  let A := num 4*T*T+(M+M)*unit v
  let D := unit v*T
  have total : Γ ⊢[PRAAx] le (A*unit (succ s)) (two*D) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [D]; ipra_ring)
      (Common.add_le_add (mul_le_mul_right T sampleCostPaid) (mul_le_mul_right (unit v) meshCostPaid))
  have twice : Γ ⊢[PRAAx] unit (succ s) ≐ unit s*two := pw_succ two s
  have paid : Γ ⊢[PRAAx] le (A*unit s) D :=
    Common.mul_cancel_le Common.one_le_two
      (le_congr ((congrMul (.eqRefl A) twice).eqTrans (by ipra_ring)) (.eqRefl _) total)
  have hm := unit_positive (Γ := Γ) (num 4*L)
  have hv := unit_positive (Γ := Γ) v
  have hT : Γ ⊢[PRAAx] le one T := positive_product S (refinement L) hS hm
  exact distance_radius_mono _ _ _ _ one (unit s) (positive_product _ _ hv hT) (unit_positive s)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid)
    (scheduled_derivatives_distance v q o J k l S H j (refinement L) hq ho hS hm hj hH hk hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeCofinality
