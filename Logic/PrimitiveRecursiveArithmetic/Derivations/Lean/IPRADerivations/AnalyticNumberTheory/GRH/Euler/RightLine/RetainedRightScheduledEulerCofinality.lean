import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightCofinalRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightScheduledEulerComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedSchedule

/-! The original scheduled derivative and sampled Euler product compare at any requested dyadic precision. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerCofinality

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterPrunedSampling (inputPrecision stridedComparisonCost)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerRectangularComparison (originalProduct)
open RetainedFullReportEvaluatorAgreement (comparisonCost)
open RetainedRightCofinalCosts (elementary_costs_paid)
open RetainedRightCofinalRadius (scheduled_radius_paid)
open RetainedRightScheduledEulerComparison (scheduled_derivative_against_euler_product)
open RetainedRightShortCutoffAlignment (shortSide)
open RetainedRightStridedSchedule (characterPrecision character_guard cutoff cutoff_binary_length cutoff_positive
  cutoff_upper height_guard mesh mesh_guard mesh_lower mesh_upper phase_guard precision refinement short_side_power
  source_guards stage)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The geometric data and the literal numerator bounds start the
common dyadic schedule at a precision sufficient for the given report. -/
def reserve (s q J S H : PTm n) : PTm n :=
  let R := outerNumerator J
  let obs := comparisonCost q J H+stridedComparisonCost q H (num 16)
  let deriv := magnitude q J*R*R*R
  let geom := binaryLength q+(binaryLength H+binaryLength S)
  let costs := binaryLength obs+(binaryLength deriv+binaryLength sampleCost)
  s+num 32+(geom+costs)

/-- At the fixed original right-edge vertex, the actual scheduled
Taylor derivative and the negative product of the actual finite Euler
and Dirichlet heads are within the requested dyadic unit. Every numerical
clock and refinement is computed from the original report and tolerance. -/
theorem scheduled_derivative_at_cofinal_clock (s q o J S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let L := reserve s q J S H
    let u := stage L
    let p := precision L
    let T := mesh S L
    let i := j*refinement L
    let M := cutoff q L
    let X := succ (pred M)
    let K := cutoffClock X (inputPrecision u M) p i (T*H) T
    let k := clock u
    let F := tableAt q o J k (coefficientPrecisionFor q J k)
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalHornerDerivative.evaluate F (centeredVertex J S H (two*S) j))
      (qnegative (originalProduct q o (characterPrecision L) p K p i (T*H) T X)) one (unit s) := by
  intro L u p T i M X K k F
  let R := outerNumerator J
  let Ct := comparisonCost q J H
  let Cr := stridedComparisonCost q H (num 16)
  let derivative := magnitude q J*R*R*R
  let G := binaryLength q+(binaryLength H+binaryLength S)
  let C := binaryLength (Ct+Cr)+(binaryLength derivative+binaryLength sampleCost)
  have base : Γ ⊢[PRAAx] le (s+num 32) L := le_add_right (s+num 32) (G+C)
  have geom : Γ ⊢[PRAAx] le G L :=
    le_trans (le_add_right G C) (le_add_left (G+C) (s+num 32))
  have costs : Γ ⊢[PRAAx] le C L :=
    le_trans (le_add_left C G) (le_add_left (G+C) (s+num 32))
  have qL : Γ ⊢[PRAAx] le (binaryLength q) L := le_trans (le_add_right _ _) geom
  have HS : Γ ⊢[PRAAx] le (binaryLength H+binaryLength S) L :=
    le_trans (le_add_left _ _) geom
  have HL : Γ ⊢[PRAAx] le (binaryLength H) L := le_trans (le_add_right _ _) HS
  have SL : Γ ⊢[PRAAx] le (binaryLength S) L := le_trans (le_add_left _ _) HS
  have obsL : Γ ⊢[PRAAx] le (binaryLength (Ct+Cr)) L := le_trans (le_add_right _ _) costs
  have coeff : Γ ⊢[PRAAx] le (binaryLength derivative+binaryLength sampleCost) L :=
    le_trans (le_add_left _ _) costs
  have derivativeL : Γ ⊢[PRAAx] le (binaryLength derivative) L := le_trans (le_add_right _ _) coeff
  have sampleL : Γ ⊢[PRAAx] le (binaryLength sampleCost) L := le_trans (le_add_left _ _) coeff
  have h32 : Γ ⊢[PRAAx] le (num 32) L := le_trans (le_add_left _ _) base
  have hL : Γ ⊢[PRAAx] le one L := le_trans (Common.one_le_succ (num 31)) h32
  have h3 : Γ ⊢[PRAAx] le (num 3) L :=
    le_trans (le_of_eq_add (d := num 29) (by ipra_ring)) h32
  have hXEq : Γ ⊢[PRAAx] M ≐ X := Common.pos_of_one_le (cutoff_positive q L hq)
  have bin : Γ ⊢[PRAAx] binaryLength M ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [hXEq] using [subst_binaryLength]
  have hX : Γ ⊢[PRAAx] le X (unit (num 257*L)) :=
    le_congr hXEq (.eqRefl _) (cutoff_upper q L qL)
  have hB : Γ ⊢[PRAAx] le (binaryLength X) (num 257*L) :=
    le_congr bin (.eqRefl _) (cutoff_binary_length q L qL)
  have hObs := le_trans (binary_length_correct (Ct+Cr)).andE₁ (unit_monotone obsL)
  have hDeriv := le_trans (binary_length_correct derivative).andE₁ (unit_monotone derivativeL)
  have hSample := le_trans (binary_length_correct (sampleCost : PTm n)).andE₁ (unit_monotone sampleL)
  have costsPaid := elementary_costs_paid s L T X (binaryLength X) Ct Cr derivative base
    (mesh_lower S L hS) (mesh_upper S L SL) hX hB hObs hDeriv hSample
  have rectEq := congrMul (.eqRefl (num 256)) (short_side_power (Γ := Γ) L).eqSymm
  have paid := scheduled_radius_paid s T X (binaryLength X) (shortSide u) p u Ct Cr derivative
    costsPaid.andE₁ costsPaid.andE₂.andE₁ costsPaid.andE₂.andE₂.andE₁
    (le_congr (.eqRefl _) rectEq costsPaid.andE₂.andE₂.andE₂)
  have hm := unit_positive (Γ := Γ) (num 4*L)
  have hT := positive_product S (refinement L) hS hm
  have hP := unit_positive (Γ := Γ) p
  have hU := unit_positive (Γ := Γ) u
  have hY := unit_positive (Γ := Γ) (num 16*u)
  have hW := positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 255)) hY)
    (positive_product _ _ hP hP)
  have den := positive_product _ _ (positive_product _ _ hT
    (positive_product _ _ (positive_product _ _ hT hP) hW)) hU
  have finite := scheduled_derivative_against_euler_product u u q o J (characterPrecision L) p S H j
    (refinement L) (source_guards q o S L hq ho hS hL) (character_guard L) hS hm hj hH
    (le_refl u) (height_guard q H L hq HL) (phase_guard q L qL) (mesh_guard q S L hS qL h3)
  exact distance_radius_mono _ _ _ _ one (unit s) den (unit_positive s)
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightScheduledEulerCofinality
