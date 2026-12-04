import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalPoleDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPrefixRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement

/-! Keep the original aligned principal cutoff and retime only the
row observations, paying this change with the prescribed clock. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalBoundaryLaterSample

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qone)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor)
open RawCharacterWeightedPhaseAgreement (coordinate)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRawPrefixRetiming (corrected_later)
open PrincipalRegularizedBandSchedule (windowBudget)
open PrincipalTaylorOuterAgreement (comparisonCost prefixCost)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (sample workingPrecision)
open PrincipalTaylorPrescribedBudget (cutoff phasePrecision radius prescribedStage shell suffixPrecision)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterRealWeightAgreement (rawClock comparisonBit)
open RawCharacterCommonTaylorRow (observationClockAtRadius meshPrecisionAtRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def alignedBlocks (q J L : PTm n) : PTm n :=
  dyadic (shell q J (workingPrecision q J zero) (prescribedStage q J L))

def oldPhase (q J L : PTm n) : PTm n :=
  phasePrecision q J (workingPrecision q J zero) (prescribedStage q J L)

def oldWeight (q J L b : PTm n) : PTm n :=
  let k := prescribedStage q J L
  samplingClock q J k (radius q J (workingPrecision q J zero) k) (oldPhase q J L) b

def poleCost (N a b tpos tneg den B : PTm n) : PTm n :=
  num 4*windowBudget one N a b tpos tneg den B (binaryLength N)

def laterPhase (q J L a b tpos tneg den B : PTm n) : PTm n :=
  let N := q*alignedBlocks q J L
  oldPhase q J L+num 3+binaryLength (poleCost N a b tpos tneg den B)+binaryLength N

def laterWeight (q J L a b tpos tneg den B : PTm n) : PTm n :=
  oldWeight q J L b+rawClock (laterPhase q J L a b tpos tneg den B) b

theorem later_phase_guards (q J L a b tpos tneg den B : PTm n) :
    let N := q*alignedBlocks q J L
    let p := laterPhase q J L a b tpos tneg den B
    Γ ⊢[PRAAx] le (oldPhase q J L) p ⋏ (le (num 3) p ⋏
      (le (poleCost N a b tpos tneg den B) (unit p) ⋏ le N (unit p))) := by
  intro N p
  let C := poleCost N a b tpos tneg den B
  let R := oldPhase q J L
  have h1 : Γ ⊢[PRAAx] le R p := by
    dsimp only [p, laterPhase]
    exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have h3 : Γ ⊢[PRAAx] le (num 3) p := by
    dsimp only [p, laterPhase]
    exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have hC : Γ ⊢[PRAAx] le (binaryLength C) p :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have hN : Γ ⊢[PRAAx] le (binaryLength N) p := le_add_left _ _
  exact .andI h1 (.andI h3 (.andI
    (le_trans (binary_length_correct C).andE₁ (GaussianExponentialReference.unit_monotone hC))
    (le_trans (binary_length_correct N).andE₁ (GaussianExponentialReference.unit_monotone hN))))

theorem later_weight_guards (q J L a b tpos tneg den B : PTm n) :
    let K := laterWeight q J L a b tpos tneg den B
    let p := laterPhase q J L a b tpos tneg den B
    Γ ⊢[PRAAx] le (oldWeight q J L b) K ⋏ le (rawClock p b) K :=
  .andI (le_add_right _ _) (le_add_left _ _)

/-- The literal aligned cutoff has room for every proposed initial
block up to (10(J+11)+1). -/
theorem initial_block_fits (q J L V : PTm n)
    (hV : Γ ⊢[PRAAx] le V (succ (num 10*(J+num 11)))) :
    Γ ⊢[PRAAx] le V (alignedBlocks q J L) := by
  let A := anchor J
  let C := comparisonCost q A
  let W := workingPrecision q J zero
  let k := prescribedStage q J L
  let s := shell q J W k
  have hinit : Γ ⊢[PRAAx] le (succ (num 10*(J+num 11))) A := by
    have ae : Γ ⊢[PRAAx] A ≐ num 1024*((J+num 12)*(J+num 12)) :=
      congrMul (pw_numeral 2 10) (Common.pw_two _)
    refine le_congr (.eqRefl _) ae.eqSymm ?_
    ipra_le 1024*sl (zero_le (J*J))+24566*sl (zero_le J)+147345
  have hA : Γ ⊢[PRAAx] le A C := by
    dsimp only [C,comparisonCost,prefixCost]
    ipra_le 15*sl (zero_le (monus A one))+14*sl (zero_le A)+
      sl (zero_le (PrincipalTaylorCommonCutoff.cutoffCost q A))+
      sl (zero_le (PrincipalTaylorCommonClock.retimingCost A))+16
  have hWs : Γ ⊢[PRAAx] le W s := by
    dsimp only [s,shell,suffixPrecision]
    have h := mul_le_mul_left (W+binaryLength (QuarticTaylorBudgets.termCountFor q J k))
      (Common.one_le_succ (Γ := Γ) (num 128))
    exact le_trans (le_add_right _ _) (le_congr (Common.mul_one_right _) (mul_comm _ _) h)
  have hbits : Γ ⊢[PRAAx] le (binaryLength C) (two*s) :=
    le_trans (le_add_left _ _) (le_trans hWs
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right s Common.one_le_two)))
  exact le_trans hV (le_trans hinit (le_trans hA (le_trans (binary_length_correct C).andE₁
    (GaussianExponentialReference.unit_monotone hbits))))

private theorem phase_le_weight (q J L b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (oldPhase q J L) (oldWeight q J L b) := by
  let P := oldPhase q J L
  let k := prescribedStage q J L
  let v := observationClockAtRadius P (radius q J (workingPrecision q J zero) k) (anchor J)
    (QuarticTaylorBudgets.termCountFor q J k)
  have p : Γ ⊢[PRAAx] le P v := by
    unfold v observationClockAtRadius meshPrecisionAtRadius GaussianFastValueCut.exponent
    exact le_trans (le_add_right _ _) (le_add_right _ _)
  have mul : Γ ⊢[PRAAx] le v (v*b) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left v hb)
  exact le_trans p (le_trans mul (le_trans (le_succ_self _) (le_add_right _ _)))

private theorem clock_row_budget (q J L : PTm n) :
    let A := anchor J
    let N := q*alignedBlocks q J L
    Γ ⊢[PRAAx] le (rowCost N A A (num 4)) (unit (oldPhase q J L)) := by
  intro A N
  let C := comparisonCost q A
  let b := binaryLength N
  let c := binaryLength C
  have hN := (binary_length_correct (Γ := Γ) N).andE₁
  have hC := (binary_length_correct (Γ := Γ) C).andE₁
  have row : Γ ⊢[PRAAx] le (rowCost N A A (num 4)) (C*N) := by
    dsimp only [C, comparisonCost, prefixCost, rowCost]
    ipra_le 𝔞 N*sl (zero_le (PrincipalTaylorCommonCutoff.cutoffCost q A))+
      𝔞 N*sl (zero_le (PrincipalTaylorCommonClock.retimingCost A))+
      11*𝔞 N*sl (zero_le (monus A one)) + 11*𝔞 N*sl (zero_le A)+12*sl (zero_le N)
  have p : Γ ⊢[PRAAx] unit (oldPhase q J L) ≐ unit c*unit b := by
    change Γ ⊢[PRAAx] unit ((zero+c)+b) ≐ unit c*unit b
    exact (congrAp2 powF (congrAdd (zero_add c) (.eqRefl b)) (.eqRefl _)).eqTrans (pw_add two c b)
  exact le_trans row (le_congr (.eqRefl _) p.eqSymm (Common.mul_le_mul hC hN))

/-- The original coarse raw observation can be read at one common
larger root and phase clock with at most one unit of absolute error. -/
theorem against_original (q J L a b tpos tneg den z B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) :
    let p := laterPhase q J L a b tpos tneg den B
    let K := laterWeight q J L a b tpos tneg den B
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (q*alignedBlocks q J L) q K p a b tpos tneg den (anchor J) z)
      (sample q J L zero a b tpos tneg den z) one one := by
  intro p K
  let N := q*alignedBlocks q J L
  let A := anchor J
  let p₀ := oldPhase q J L
  let K₀ := oldWeight q J L b
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul _ _ hq (unit_positive _)
  have phase := (later_phase_guards (Γ := Γ) q J L a b tpos tneg den B).andE₁
  have weight := (later_weight_guards (Γ := Γ) q J L a b tpos tneg den B).andE₁
  have dist := corrected_later N q K₀ K p₀ p a b tpos tneg den A z A
    hq hN hb hd hz (phase_le_weight q J L b hb) weight phase
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive p₀) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (clock_row_budget q J L)) dist

/-- The later sample pays every pole row at the original aligned
cutoff, so the finite tail can be applied without an external clock. -/
theorem later_base_tail (q J L V a b tpos tneg den z B d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (hcut : Γ ⊢[PRAAx] le V (alignedBlocks q J L)) (hstart : Γ ⊢[PRAAx] le (num 10*B) (q*V))
    (hB : Γ ⊢[PRAAx] le (num 8) B) (hD : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor (anchor J) z) qone ≐ coordinate a b tpos tneg den)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (d*a)) :
    let N := q*alignedBlocks q J L
    let p := laterPhase q J L a b tpos tneg den B
    let K := laterWeight q J L a b tpos tneg den B
    Γ ⊢[PRAAx] distanceBounded (baseRegularized N K p a b tpos tneg den (anchor J) z)
      (baseRegularized (q*V) K p a b tpos tneg den (anchor J) z) (d*(num 5*(B*B)+one)) one := by
  intro N p K
  have phase := later_phase_guards (Γ := Γ) q J L a b tpos tneg den B
  have weight := later_weight_guards (Γ := Γ) q J L a b tpos tneg den B
  exact PrincipalPoleDyadicBound.finite_tail N (q*V) K p a b tpos tneg den (anchor J) z B d
    (Common.one_le_mul _ _ hq hV) (mul_le_mul_left q hcut) hstart hB hD hs hz hden hb hab weight.andE₂
    phase.andE₂.andE₁ phase.andE₂.andE₂.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalBoundaryLaterSample
