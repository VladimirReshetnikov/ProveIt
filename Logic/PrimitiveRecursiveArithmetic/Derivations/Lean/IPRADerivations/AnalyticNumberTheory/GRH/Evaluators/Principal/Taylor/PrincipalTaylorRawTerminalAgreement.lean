import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPrefixRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawTerminalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorOuterAgreement

/-! Compare every sufficiently late literal corrected raw cutoff with one
original scheduled principal Taylor observation on the report strip. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorRawTerminalAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalPowerDifference (bounded_sum_one)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalRawTerminalCutoff (stepsTo terminalClock final_band terminal_at_later)
open PrincipalTaylorCommonCutoff (report_integral_radius)
open PrincipalTaylorOuterAgreement (comparisonCost)
open PrincipalTaylorOuterRows (rawClockAtStage)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalComparisonSchedule (degreeStage outerShell outerPrecision outer_bounds scale scale_lower)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorDegreeBudget (innerNumerator)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The outer Taylor window begins on this geometric scale for the
report's lower real-part guard `b ≤ 32*a`. -/
def startingScale (q J s R : PTm n) : PTm n := num 512*scale q J s R

def outerCutoff (q J s R : PTm n) : PTm n := shortCutoff q (outerShell q J s R)

def phaseClock (N q J s R B a b tpos tneg den : PTm n) : PTm n :=
  let t := startingScale q J s R
  maximum (outerPrecision q J s R)
    (terminalClock N q t (stepsTo N q (num 32) t) a b tpos tneg den B (num 32))

def weightClockAtStage (q J s R k p b : PTm n) : PTm n :=
  maximum (rawClockAtStage q J s R k b) (rawClock p b)

def weightClock (q J s R p b : PTm n) : PTm n := weightClockAtStage q J s R (degreeStage q J s R) p b

private def tailCost (q R C B : PTm n) : PTm n :=
  num 3*PrincipalRegularizedCofinalTail.cost q R C B (num 32)+PrincipalRawResidualBand.cost q C B

private def clockCost (A : PTm n) : PTm n := (monus A one+A+one)*num 4

def cost (q R C B A : PTm n) : PTm n := tailCost q R C B+(clockCost A+comparisonCost q A)

ipra_subst cost [tailCost,clockCost,PrincipalRegularizedCofinalTail.subst_cost,PrincipalRawResidualBand.cost,
  PrincipalTaylorOuterAgreement.comparisonCost, PrincipalTaylorOuterAgreement.prefixCost,
  PrincipalTaylorCommonCutoff.subst_cutoffCost,PrincipalTaylorCommonClock.retimingCost,two]

private theorem starting_cutoff (q J s R : PTm n) :
    Γ ⊢[PRAAx] PrincipalRegularizedCofinalTail.cutoff q (num 32) (startingScale q J s R) ≐
      outerCutoff q J s R := by
  exact congrMul (.eqRefl q) (congrAp2 powF
    (by dsimp only [startingScale,outerShell]; ipra_ring) (.eqRefl two))

private theorem terminal_payment (q R C B t steps s : PTm n) (hs : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (PrincipalRawTerminalCutoff.cost q R C B (num 32) steps*unit s)
      (tailCost q R C B*unit (t+steps)) := by
  let D := PrincipalRegularizedCofinalTail.cost q R C B (num 32)
  let E := PrincipalRawResidualBand.cost q C B
  let U := unit steps
  have hU : Γ ⊢[PRAAx] le one U := unit_positive steps
  have predU : Γ ⊢[PRAAx] le (pred U) U :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hU).eqSymm (le_succ_self _)
  have growth : Γ ⊢[PRAAx] le (two*D*pred U+D+E) ((num 3*D+E)*U) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (add_le_add₂ (mul_le_mul_left (two*D) predU)
        (le_congr (Common.mul_one_right D) (.eqRefl _) (mul_le_mul_left D hU)))
        (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E hU)))
  have scale : Γ ⊢[PRAAx] tailCost q R C B*unit (t+steps) ≐ (num 3*D+E)*U*unit t :=
    (congrMul (.eqRefl _) (pw_add two t steps)).eqTrans (by change Γ ⊢[PRAAx] (num 3*D+E)*(unit t*U) ≐ _; ipra_ring)
  exact le_congr (.eqRefl _) scale.eqSymm (le_trans (mul_le_mul_right (unit s) growth) (mul_le_mul_left _ (unit_monotone hs)))

private theorem phase_before_weight (p B A M b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le p (rawClock (observationClockAtRadius p B A M) b) := by
  let u := observationClockAtRadius p B A M
  have small : Γ ⊢[PRAAx] le p u :=
    le_trans (le_add_right p _) (le_add_right (meshPrecisionAtRadius p B A) M)
  have mid : Γ ⊢[PRAAx] le u (u*b) :=
    le_congr (Common.mul_one_right u) (.eqRefl _) (mul_le_mul_left u hb)
  exact le_trans small (le_trans mid (le_trans (le_succ_self _) (le_add_right _ _)))

/-- The larger cutoff may end anywhere inside the period. Arbitrary
later phase and weight clocks still compare with the same literal
principal value returned at the computed Taylor stage. -/
theorem against_stage (N q J s R R₀ B k a b tpos tneg den K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le b (num 32*a))
    (hphase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R₀ one)
    (hcoordinate : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hlo : Γ ⊢[PRAAx] le (degreeStage q J s R) k)
    (hhi : Γ ⊢[PRAAx] le k (unit (succ (scale q J s R))))
    (hR : Γ ⊢[PRAAx] le R₀ R) (hB : Γ ⊢[PRAAx] le (num 10*B) R)
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J s R) N)
    (hp : Γ ⊢[PRAAx] le (phaseClock N q J s R B a b tpos tneg den) p)
    (hK : Γ ⊢[PRAAx] le (weightClockAtStage q J s R k p b) K) :
    let A := anchor J
    let C := monus A one+A
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p a b tpos tneg den A z)
      (principalValue q J k z) (cost q R₀ C B A) (unit s) := by
  let A := anchor J
  let W := monus A one
  let C := W+A
  let z := centeredQuery J a b tpos tneg den
  let t := startingScale q J s R
  let H := outerCutoff q J s R
  let P := outerPrecision q J s R
  let K₀ := rawClockAtStage q J s R k b
  let steps := stepsTo N q (num 32) t
  let L := terminalClock N q t steps a b tpos tneg den B (num 32)
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have hA := anchor_positive (Γ := Γ) J
  have hzA := report_integral_radius J z hz
  have hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one :=
    bounded_sum_one (radius_bounded W one (le_refl _)) hzA
  have lo := scale_lower (Γ := Γ) q J s R
  have hM := RetainedLocalTermCountBound.term_count_upper q J (scale q J s R)
    lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have outer := outer_bounds q J s R hq hM
  have hs : Γ ⊢[PRAAx] le s t := le_trans lo.andE₂.andE₂.andE₂.andE₁
    (by unfold t startingScale; ipra_le 511*sl (zero_le (scale q J s R)))
  have hcut : Γ ⊢[PRAAx] PrincipalRegularizedCofinalTail.cutoff q (num 32) t ≐ H := starting_cutoff q J s R
  have start := le_congr (.eqRefl R) hcut.eqSymm outer.start
  have halt := final_band N q (num 32) t hq (le_of_eq_add (d := num 31) (by ipra_ring)) (le_congr hcut.eqSymm (.eqRefl N) hN)
  have raw := terminal_at_later N q t steps K p a b tpos tneg den R₀ (num 32) A z C B
    hq hb hab hden hphase (le_trans hR start)
    (le_trans hB start) hC hcoordinate hA (.eqRefl _) halt.andE₁ halt.andE₂
    (le_trans (maximum_right P L) hp) (le_trans (maximum_right K₀ (rawClock p b)) hK)
  have atH : Γ ⊢[PRAAx] rawCorrected (PrincipalRegularizedCofinalTail.cutoff q (num 32) t)
      q K p a b tpos tneg den A z ≐ rawCorrected H q K p a b tpos tneg den A z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [hcut, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
        .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]
  have first := distance_radius_mono _ _ _ _ _ _ (unit_positive (t+steps)) hU
    (terminal_payment q R₀ C B t steps s hs) (distance_congr (.eqRefl _) atH (.eqRefl _) (.eqRefl _) raw)
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul _ _ hq (unit_positive _)
  have hk₀ : Γ ⊢[PRAAx] le P K₀ := phase_before_weight P _ _ _ b hb
  have retime := PrincipalRawPrefixRetiming.corrected_later H q K₀ K P p a b tpos tneg den A z A
    hq hH hb hden hzA hk₀ (le_trans (maximum_left K₀ (rawClock p b)) hK) (le_trans (maximum_left P L) hp)
  have binary : Γ ⊢[PRAAx] le (H*U) (unit P) :=
    le_congr (.eqRefl _) ((pw_add two s (GaussianRootSchedule.binaryLength H)).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_right U (GaussianRootSchedule.binary_length_correct H).andE₁)
  have pay : Γ ⊢[PRAAx] le (rowCost H A A (num 4)*U) (clockCost A*unit P) :=
    le_congr (by unfold rowCost clockCost; ipra_ring) (.eqRefl _) (mul_le_mul_left (clockCost A) binary)
  have second := distance_radius_mono _ _ _ _ _ _ (unit_positive P) hU pay retime
  have third := PrincipalTaylorOuterAgreement.against_stage q J s R k a b tpos tneg den hq hb hden hz hlo hhi
  exact distance_triangle_same _ _ _ _ _ _ hU first (distance_triangle_same _ _ _ _ _ _ hU second third)

/-- Specialization to the originally chosen outer Taylor stage. -/
theorem against_later_original (N q J s R₀ B a b tpos tneg den K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le b (num 32*a))
    (hphase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R₀ one)
    (hcoordinate : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J s (R₀+num 10*B)) N)
    (hp : Γ ⊢[PRAAx] le (phaseClock N q J s (R₀+num 10*B) B a b tpos tneg den) p)
    (hK : Γ ⊢[PRAAx] le (weightClock q J s (R₀+num 10*B) p b) K) :
    let R := R₀+num 10*B
    let A := anchor J
    let C := monus A one+A
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p a b tpos tneg den A z)
      (principalValue q J (degreeStage q J s R) z) (cost q R C B A) (unit s) := by
  let R := R₀+num 10*B
  exact against_stage N q J s R R B (degreeStage q J s R) a b tpos tneg den K p hq hb hden hab
    (bounded_radius_mono_one (le_add_right R₀ _) hphase) hcoordinate hz (le_refl _)
    (unit_monotone (le_succ_self _)) (le_refl _) (le_add_left _ R₀) hN hp hK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorRawTerminalAgreement
