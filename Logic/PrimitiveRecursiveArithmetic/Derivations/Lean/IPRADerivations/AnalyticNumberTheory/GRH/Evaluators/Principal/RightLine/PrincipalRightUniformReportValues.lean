import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit

/-! The original principal Taylor values retime uniformly over every rational
query in the right chart, with no dependence on an ordinate denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportValues

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalBoundaryCoordinates (chart_readback coordinate_bound realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryPhase (chart_phase_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (observationStage later_observation)
open PrincipalTaylorScheduledTable (scheduled_table_at)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RetainedTaylorDegreeBudget (radius_numerators innerNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both source clocks are fixed by the physical height bound alone. -/
def valueStage (q J s H : PTm n) : PTm n := observationStage q J s (H+num 4) (H+num 4)

ipra_subst valueStage [PrincipalTaylorStageAgreement.observationStage,PrincipalTaylorStageAgreement.firstStage,
  PrincipalTaylorStageAgreement.pairCost,PrincipalTaylorRawTerminalAgreement.subst_cost,
  RetainedLocalComparisonSchedule.degreeStage,RetainedLocalComparisonSchedule.scale,
  QuarticTaylorCoefficientProgram.subst_anchor,GaussianRootSchedule.subst_binaryLength,two]

private theorem chart_radius_payment (J : PTm n) : Γ ⊢[PRAAx]
    le (monus (num 16*anchor J) one*num 128) (innerNumerator J*num 16) := by
  let A := anchor J
  let R := monus (num 16*A) one
  let P := innerNumerator J
  have hA : Γ ⊢[PRAAx] le one (num 16*A) := positive_product _ _ (Common.one_le_succ (num 15)) (anchor_positive J)
  have hR := natEq (eq_add_of_le hA)
  have hP : Γ ⊢[PRAAx] num 128*A ≐ two+P :=
    (congrMul (pw_numeral 2 7).eqSymm (.eqRefl A)).eqTrans
      ((radius_numerators J).andE₂.andE₂.eqTrans (by dsimp only [RetainedTaylorDegreeBudget.outerNumerator,P]; ipra_ring))
  have hp := natEq hP
  apply le_of_eq_add (d := num 96)
  apply deriveNat
  change Groth.ι (IPRA.Q.mk Γ (P*num 16)) = Groth.ι (IPRA.Q.mk Γ ((R*num 128)+num 96))
  ipra_simps
  linear_combination -16*hp+128*hR

/-- Any two sufficiently late original source polynomials agree at each actual
right-chart query, at a common stage independent of the selected rational mesh. -/
theorem uniform_chart_values (q J s S H j w k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hk : Γ ⊢[PRAAx] le (valueStage q J s H) k) (hl : Γ ⊢[PRAAx] le (valueStage q J s H) l) :
    let z := chartPoint (vertexCenter J S H j) w
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) z) (evaluate (source q J l) z) two (unit s) := by
  intro z
  let E := rawDen z
  let a := realNumerator (anchor J) z
  let y := imaginaryPositive z
  let t := imaginaryNegative z
  let x := RetainedLocalEvaluatorAgreement.centeredQuery J a E y t E
  let R := H+num 4
  have read := chart_readback (Γ := Γ) J S H j w hS hH hj hw
  have hE : Γ ⊢[PRAAx] le one E := read.andE₁
  have hx : Γ ⊢[PRAAx] x ≐ z := read.andE₂.andE₂
  have coord := coordinate_bound J S H j w hS hH hj hw
  have phase := chart_phase_bound J S H j w hS hH hj hw
  have hab : Γ ⊢[PRAAx] le E (num 32*a) := le_trans read.andE₂.andE₁
    (le_of_eq_add (d := num 16*a) (by ipra_ring))
  have hz : Γ ⊢[PRAAx] bounded x (innerNumerator J) (num 128) :=
    bound_congr hx.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 15)) (Common.one_le_succ (num 127))
        (chart_radius_payment J) (chart_query_radius J S H j w hS hH hj hw))
  let c := observationStage q J s R R
  have first : Γ ⊢[PRAAx] distanceBounded (principalValue q J k x) (principalValue q J c x) one (unit s) :=
    later_observation q J s R R a E y t E k hq hE hE hab phase coord hz hk
  have second : Γ ⊢[PRAAx] distanceBounded (principalValue q J l x) (principalValue q J c x) one (unit s) :=
    later_observation q J s R R a E y t E l hq hE hE hab phase coord hz hl
  have model (v : PTm n) : Γ ⊢[PRAAx] principalValue q J v x ≐ evaluate (source q J v) z :=
    evaluate_congr (scheduled_table_at q J v) hx
  have hD := unit_positive (Γ := Γ) s
  exact distance_congr (model k) (model l) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD first (distance_symmetric _ _ _ _ hD second))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUniformReportValues
