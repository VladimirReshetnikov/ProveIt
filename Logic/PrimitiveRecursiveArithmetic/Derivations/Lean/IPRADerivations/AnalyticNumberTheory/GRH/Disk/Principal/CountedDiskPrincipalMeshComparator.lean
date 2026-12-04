import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshActiveRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorInnerRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAgreement

/-! The active raw comparator and original signed mesh use the
same exact centered query. The retained coefficient schedule pays
the extra precision needed for the source lower test. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshComparator

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (chart_readback realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshActiveRadius (eligible_active_radius)
open CountedDiskPrincipalMeshBudget (meshExponent report_stage exponent_reserve)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance comparison_of_cleared
  squared_tolerance_represents)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open PrincipalTaylorCommonPoleTable (atSchedule)
open PrincipalTaylorInnerRetiming (scheduled_inner_error)
open PrincipalTaylorOuterAgreement (against_active_window comparisonCost)
open PrincipalTaylorPrescribedAgreement (workingPrecision cost_bits)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell active_guards_extended
  majorantBits suffixPrecision prescribed_stage_eq)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorSplit (source subst_source)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (anchor_decomposition reducedAnchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def floorDenominator (q J L : PTm n) : PTm n := unit (succ (meshExponent q J L))

def precision (q J L : PTm n) : PTm n := succ (meshExponent q J L)+two

def rawSample (q J L a b tpos tneg den : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let P := inputPrecision s N
  let K := samplingClock q J k B P b
  rawCorrected N q K P a b tpos tneg den (anchor J) (centeredQuery J a b tpos tneg den)

private theorem stage_eq (q J L : PTm n) :
    Γ ⊢[PRAAx] prescribedStage q J L ≐ succ (reportSplitStage q J L) :=
  (prescribed_stage_eq q J L).eqTrans (report_stage q J L).eqSymm

private theorem work_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (workingPrecision q J (precision q J L))
      (prescribedStage q J L+num 60*majorantBits q J) := by
  let B := majorantBits q J
  let v := binaryLength (num 128*L)
  let C := comparisonCost q (anchor J)
  have hc := cost_bits q J hq
  have e := natEq (prescribed_stage_eq (Γ := Γ) q J L)
  change 𝔞 (prescribedStage q J L) = 𝔞 (B*(num 13+num 11*v)+num 4) at e
  unfold workingPrecision precision meshExponent
  change Γ ⊢[PRAAx] le (succ (B*(num 13+num 11*(v+num 5)))+two+binaryLength C)
    (prescribedStage q J L+num 60*B)
  ipra_le sl hc+sl (zero_le B)+1 using
    linear_combination e

private theorem retime_payment (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (num 5*unit (precision q J L)) (one*unit (succ (two*prescribedStage q J L))) := by
  let E := meshExponent q J L
  let p := precision q J L
  let k := prescribedStage q J L
  have reserve := le_congr (.eqRefl _) (congrMul (.eqRefl two) (stage_eq q J L).eqSymm)
    (exponent_reserve q J L hL)
  have toEdge : Γ ⊢[PRAAx] le (p+num 3) (succ (two*k)) := by
    change Γ ⊢[PRAAx] le (succ E+two+num 3) (succ (two*k))
    exact le_trans (by ipra_le 2) (le_trans reserve (le_succ_self _))
  have eight : Γ ⊢[PRAAx] le (num 5) (unit (num 3)) :=
    le_congr (.eqRefl _) (pw_numeral 2 3).eqSymm (le_of_eq_add (d := num 3) (by ipra_ring))
  exact le_congr (mul_comm _ _) (one_mul _).eqSymm
    (le_trans (mul_le_mul_left (unit p) eight)
      (le_congr (pw_add two p (num 3)) (.eqRefl _) (unit_monotone toEdge)))

/-- Meet the actual original scheduled source with the raw comparator
at the paid mesh precision plus the retimed coefficient error. -/
theorem against_source (q J L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)) :
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawSample q J L a b tpos tneg den)
      (evaluate (source q J (succ (reportSplitStage q J L))) z) two (unit (precision q J L)) := by
  let k := prescribedStage q J L
  let p := precision q J L
  let s := workingPrecision q J p
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let C := comparisonCost q (anchor J)
  let z := centeredQuery J a b tpos tneg den
  have hl := le_trans (Common.one_le_succ (num 7)) hL
  have pay := active_guards_extended q J L s hq hL (work_paid q J L hq)
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ hq (unit_positive _)
  have wide := against_active_window q J s k N B (suffixPrecision q J s k) a b tpos tneg den
    hq hb hd hz hN pay.radiusCap pay.shorter pay.mesh pay.adjacent pay.suffix pay.sumPaid
  have firstPaid : Γ ⊢[PRAAx] le (C*unit p) (one*unit s) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans (pw_add two p (binaryLength C)).eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit p) (binary_length_correct C).andE₁)
  have first := distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive p) firstPaid wide
  have second := scheduled_inner_error q J k z hq (report_integral_radius_at 3 J z hz)
  have fit := retime_payment q J L hl
  have out := distance_triangle_same _ _ _ _ _ _ (unit_positive p) first
    (distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive p) fit second)
  have src : Γ ⊢[PRAAx] evaluate (source q J k) z ≐
      evaluate (source q J (succ (reportSplitStage q J L))) z := by
    ipra_congr (evaluate (source (var 0) (var 1) (var 2)) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl J,stage_eq q J L,.eqRefl z] using [subst_source,
        GaussianRationalHorner.subst_evaluate]
  exact distance_congr (.eqRefl _) src (by ipra_ring) (.eqRefl _) out

private theorem lower_radius_mono (z a b c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (a*d) (c*b)) (ref : Γ ⊢[PRAAx] lower z c d) :
    Γ ⊢[PRAAx] lower z a b := by
  have small : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance a b) (squaredTolerance c d) := by
    apply comparison_of_cleared _ _ _ _ (b*b) (d*d)
      (positive_product _ _ hb hb) (positive_product _ _ hd hd)
      (squared_tolerance_represents a b hb) (squared_tolerance_represents c d hd)
    exact le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono h h)
  exact RationalArgmin.transitive small ref

private theorem lower_from_comparison (q J L v P : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hfloor : Γ ⊢[PRAAx] lower v one (floorDenominator q J L))
    (herr : Γ ⊢[PRAAx] distanceBounded v P two (unit (precision q J L))) :
    Γ ⊢[PRAAx] lower P (num 3) (clearanceDenominator q J L) := by
  let E := succ (meshExponent q J L)
  let B := floorDenominator q J L
  let U := unit (precision q J L)
  let D := clearanceDenominator q J L
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have shape : Γ ⊢[PRAAx] U ≐ num 4*B :=
    ((pw_add two E two).eqTrans (congrMul (.eqRefl B) (pw_numeral 2 2))).eqTrans (mul_comm _ _)
  have same : Γ ⊢[PRAAx] (two+two)*B ≐ one*U :=
    (by ipra_ring : Γ ⊢[PRAAx] (two+two)*B ≐ num 4*B).eqTrans (shape.eqSymm.eqTrans (one_mul _).eqSymm)
  have ref := lower_radius_mono v (two+two) U one B hU hB (le_congr same.eqSymm (.eqRefl _) (le_refl _)) hfloor
  have source := lower_after_error v P two two U Common.one_le_two hU ref herr
  have enough : Γ ⊢[PRAAx] le (E+num 3) (two*succ (reportSplitStage q J L)) :=
    le_trans (by dsimp only [E]; ipra_le 4) (exponent_reserve q J L hL)
  have fit : Γ ⊢[PRAAx] le (num 8*B) D :=
    le_congr (((pw_add two E (num 3)).eqTrans
      (congrMul (.eqRefl B) (pw_numeral 2 3))).eqTrans (mul_comm _ _)) (.eqRefl _) (unit_monotone enough)
  have budget : Γ ⊢[PRAAx] le (num 3*(num 4*B)) (two*D) := by
    ipra_le 2*sl fit+4*sl (zero_le B)
  exact lower_radius_mono P (num 3) D two U hD hU
    (le_congr (congrMul (.eqRefl _) shape.eqSymm) (.eqRefl _) budget) source

private theorem quarter_numerator (J : PTm n) :
    Γ ⊢[PRAAx] monus (num 4*anchor J) one ≐ radiusNumeratorAt 3 (succ (succ (reducedAnchor J))) := by
  have hA : Γ ⊢[PRAAx] anchor J ≐ succ (succ (succ (reducedAnchor J))) :=
    (anchor_decomposition J).eqTrans (by ipra_ring)
  exact Common.monus_of_eq ((congrMul (.eqRefl (num 4)) hA).eqTrans
    (by unfold radiusNumeratorAt; ipra_ring))

/-- At every eligible signed node the comparator reads the exact
chart point and meets the unchanged scheduled source. -/
theorem eligible_node_comparison (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let den := rawDen z
    let a := realNumerator (anchor J) z
    let F := rawSample q J L a den (imaginaryPositive z) (imaginaryNegative z) den
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] distanceBounded F (evaluate (source q J K) z) two (unit (precision q J L))) := by
  intro K D M B z den a F near
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  have hLp := le_trans (Common.one_le_succ (num 7)) hL
  have active := eligible_active_radius q J L S H i j u hq hLp hS hH hl hr hj hu near
  have read := chart_readback J S H j u hS hH hj hu
  have atQuery := bound_congr read.andE₂.andE₂.eqSymm (quarter_numerator J) (.eqRefl _) active
  have compared := against_source q J L a den tp tn den hq hL read.andE₁ read.andE₁ atQuery
  have sourceRead : Γ ⊢[PRAAx] evaluate (source q J K) (centeredQuery J a den tp tn den) ≐
      evaluate (source q J K) z := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2)
      with [.eqRefl _,read.andE₂.andE₂] using [GaussianRationalHorner.subst_evaluate]
  exact distance_congr (.eqRefl F) sourceRead (.eqRefl _) (.eqRefl _) compared

/-- The wider-box floor on a sufficiently accurate retained value
supplies the raw observation floor using the same two paid error units. -/
theorem raw_floor_from_source (q J L v P : PTm n)
    (hsource : Γ ⊢[PRAAx] lower P (num 3) (unit (meshExponent q J L+two)))
    (herr : Γ ⊢[PRAAx] distanceBounded v P two (unit (precision q J L))) :
    Γ ⊢[PRAAx] lower v one (floorDenominator q J L) := by
  let E := meshExponent q J L
  let U := unit (precision q J L)
  let B := floorDenominator q J L
  let W := unit (E+two)
  have hW : Γ ⊢[PRAAx] le one W := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have upW : Γ ⊢[PRAAx] U ≐ W*two :=
    (congrAp2 powF (by change Γ ⊢[PRAAx] succ E+two ≐ succ (E+two); ipra_ring) (.eqRefl two)).eqTrans
      (pw_succ two (E+two))
  have clear : Γ ⊢[PRAAx] (num 4+two)*W ≐ num 3*U :=
    (by ipra_ring : Γ ⊢[PRAAx] (num 4+two)*W ≐ num 3*(W*two)).eqTrans
      (congrMul (.eqRefl _) upW.eqSymm)
  have ref := lower_radius_mono P (num 4+two) U (num 3) W hU hW
    (le_congr clear.eqSymm (.eqRefl _) (le_refl _)) hsource
  have low := lower_after_error P v (num 4) two U Common.one_le_two hU ref
    (distance_symmetric _ _ _ _ hU herr)
  have upB : Γ ⊢[PRAAx] U ≐ B*num 4 :=
    (pw_add two (succ E) two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
  have cancel : Γ ⊢[PRAAx] one*U ≐ num 4*B :=
    (one_mul U).eqTrans (upB.eqTrans (mul_comm _ _))
  exact lower_radius_mono v one B (num 4) U hB hU
    (le_congr cancel.eqSymm (.eqRefl _) (le_refl _)) low

/-- A dyadic lower norm of the concrete raw comparator at an eligible
signed node pays the literal stored-source test. Its arithmetic
threshold has one bit of reserve below the analytic wider-box floor. -/
theorem eligible_node_lower (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let den := rawDen z
    let a := realNumerator (anchor J) z
    let F := rawSample q J L a den (imaginaryPositive z) (imaginaryNegative z) den
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] lower F one (floorDenominator q J L)) →
    (Γ ⊢[PRAAx] lower (evaluate (source q J K) z) (num 3) D) := by
  intro K D M B z den a F near floor
  exact lower_from_comparison q J L F _ (le_trans (Common.one_le_succ (num 7)) hL) floor
    (eligible_node_comparison q J L S H i j u hq hL hS hH hl hr hj hu near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshComparator
