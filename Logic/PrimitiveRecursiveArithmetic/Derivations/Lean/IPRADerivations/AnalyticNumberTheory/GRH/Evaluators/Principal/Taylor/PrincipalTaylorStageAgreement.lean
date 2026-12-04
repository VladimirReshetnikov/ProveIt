import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorRawTerminalAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageWindow

/-! The original principal Taylor evaluations are cofinally Cauchy
at actual rational report queries on the strip. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorStageAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open PrincipalTaylorRawTerminalAgreement (cost outerCutoff phaseClock weightClockAtStage)
open PrincipalTaylorStageWindow (paddedRadius window)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalComparisonSchedule (degreeStage)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorDegreeBudget (innerNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstStage (q J s R B : PTm n) : PTm n := succ (degreeStage q J s (R+num 10*B))

def pairCost (q J R B : PTm n) : PTm n :=
  let A := anchor J
  two*cost q R (monus A one+A) B A

/-- Any two late evaluations of the unmodified principal Taylor
program agree to the given uniform error. Each may have its own
computed geometric window and common coefficient clock. -/
theorem later_stages (q J s R B a b tpos tneg den k l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le b (num 32*a))
    (hphase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hcoordinate : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hk : Γ ⊢[PRAAx] le (firstStage q J s R B) k) (hl : Γ ⊢[PRAAx] le (firstStage q J s R B) l) :
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k z) (principalValue q J l z)
      (pairCost q J R B) (unit s) := by
  let R₀ := R+num 10*B
  let Rₖ := paddedRadius q J s R₀ k
  let Rₗ := paddedRadius q J s R₀ l
  let Hₖ := outerCutoff q J s Rₖ
  let Hₗ := outerCutoff q J s Rₗ
  let N := maximum Hₖ Hₗ
  let pₖ := phaseClock N q J s Rₖ B a b tpos tneg den
  let pₗ := phaseClock N q J s Rₗ B a b tpos tneg den
  let p := maximum pₖ pₗ
  let Kₖ := weightClockAtStage q J s Rₖ k p b
  let Kₗ := weightClockAtStage q J s Rₗ l p b
  let K := maximum Kₖ Kₗ
  have wk := window q J s R₀ k hk
  have wl := window q J s R₀ l hl
  have capR : Γ ⊢[PRAAx] le R R₀ := le_add_right R _
  have capB : Γ ⊢[PRAAx] le (num 10*B) R₀ := le_add_left _ R
  have lhs := PrincipalTaylorRawTerminalAgreement.against_stage N q J s Rₖ R B k a b tpos tneg den K p
    hq hb hden hab hphase hcoordinate hz wk.andE₂.andE₁ wk.andE₂.andE₂ (le_trans capR wk.andE₁)
    (le_trans capB wk.andE₁) (maximum_left Hₖ Hₗ) (maximum_left pₖ pₗ) (maximum_left Kₖ Kₗ)
  have rhs := PrincipalTaylorRawTerminalAgreement.against_stage N q J s Rₗ R B l a b tpos tneg den K p
    hq hb hden hab hphase hcoordinate hz wl.andE₂.andE₁ wl.andE₂.andE₂ (le_trans capR wl.andE₁)
    (le_trans capB wl.andE₁) (maximum_right Hₖ Hₗ) (maximum_right pₖ pₗ) (maximum_right Kₖ Kₗ)
  have positive := unit_positive (Γ := Γ) s
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold pairCost; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ positive (distance_symmetric _ _ _ _ positive lhs) rhs)

/-- Pay the explicit uniform comparison numerator before choosing the
original stage for a desired observation precision. -/
def observationStage (q J s R B : PTm n) : PTm n :=
  firstStage q J (s+binaryLength (pairCost q J R B)) R B

theorem later_observation (q J s R B a b tpos tneg den k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le b (num 32*a))
    (hphase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hcoordinate : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hk : Γ ⊢[PRAAx] le (observationStage q J s R B) k) :
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k z) (principalValue q J (observationStage q J s R B) z)
      one (unit s) := by
  let C := pairCost q J R B
  let j := s+binaryLength C
  let l := observationStage q J s R B
  have close := later_stages q J j R B a b tpos tneg den k l
    hq hb hden hab hphase hcoordinate hz hk (le_refl _)
  have pay : Γ ⊢[PRAAx] le (C*unit s) (one*unit j) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans (pw_add two s (binaryLength C)).eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive j) (unit_positive s) pay close

/-- The phase and coordinate caps used at a rational report query are
computed directly from its numerators. -/
def queryStage (q J s a tpos tneg : PTm n) : PTm n :=
  observationStage q J s (tpos+tneg) (a+(tpos+tneg))

theorem later_at_query (q J s a b tpos tneg den k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hab : Γ ⊢[PRAAx] le b (num 32*a))
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128))
    (hk : Γ ⊢[PRAAx] le (queryStage q J s a tpos tneg) k) :
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k z)
      (principalValue q J (queryStage q J s a tpos tneg) z) one (unit s) := by
  let R := tpos+tneg
  have ha : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) R :=
    add_le_add₂ (Common.monus_le_self tpos tneg) (Common.monus_le_self tneg tpos)
  have hRd : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT n)) (R*den) :=
    le_trans ha (le_congr (Common.mul_one_right R) (.eqRefl _) (mul_le_mul_left R hden))
  have hphase := ComplexPhaseVariation.coefficient_bound tpos tneg den R hden hRd
  let v := ComplexPhase.numerator tpos tneg
  have hv := le_congr (ComplexPhaseVariation.numerator_norm1 tpos tneg).eqSymm (.eqRefl _) hRd
  have ordinate : Γ ⊢[PRAAx] bounded (RawCharacterWeightedPhaseAgreement.ordinate tpos tneg den) R one :=
    GaussianGammaEulerHead.fraction_disk v R den hden
      (le_trans (GaussianL1.normSq_le_norm1_square v) (Common.mul_le_mul hv hv))
  let u := RawCharacterNamedRationalPower.weightCoordinate a b
  have hu : Γ ⊢[PRAAx] bounded u a one :=
    GaussianCoefficientNameBounds.bounded_radius_mono u a b a one hb (le_refl _)
      (mul_le_mul_left a hb) (GaussianDominantPairAlgebra.radius_bounded a b hb)
  exact later_observation q J s R (a+R) a b tpos tneg den k hq hb hden hab hphase
    (GaussianRationalPowerDifference.bounded_sum_one hu ordinate) hz hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorStageAgreement
