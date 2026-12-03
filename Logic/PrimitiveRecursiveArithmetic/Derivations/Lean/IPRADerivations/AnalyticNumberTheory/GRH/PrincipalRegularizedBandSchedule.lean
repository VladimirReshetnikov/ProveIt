import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalRawWeightDefect
import IPRADerivations.Foundations.FiniteQueryDemand

/-! A single explicitly computed root and phase clock pays for all
actual first-order defects in a geometric band. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedBandSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianNameBounds (U subst_U)
open GaussianNameArithmetic (subst_multiplyModulus)
open RawCharacterNamedRationalPower (weightData weightCoordinate)
open RawCharacterNamedAnchorExponential (subst_data)
open RawCharacterWeightedPhaseAgreement (ordinate coordinate rowCost displacement)
open RawCharacterRealWeightAgreement (rawClock comparisonBit)
open PrincipalWeightRatioName (amplification ratioExponentData ratioData)
open PrincipalRawWeightDefect (observationCost sampleCost payment defectCost raw_defect chart_coordinate)
open PrincipalZetaBoundaryBand (defects regularized_band)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst weightCoordinate [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst weightData [subst_weightCoordinate, RawCharacterNamedAnchorExponential.subst_data]
ipra_subst ordinate [ComplexPhase.subst_numerator]
ipra_subst coordinate
ipra_subst rowCost [subst_weightData, ComplexPhase.subst_data]
ipra_subst amplification
ipra_subst ratioExponentData [GaussianBoundedConstantProductName.subst_data,
  GaussianPositiveRationalLogarithm.subst_data]
ipra_subst ratioData [GaussianGammaFiniteApproximantName.exponentialInputData]
ipra_subst observationCost
ipra_subst sampleCost [subst_multiplyModulus, RawCharacterNamedAnchorExponential.subst_data]
ipra_subst payment [subst_unit]
ipra_subst comparisonBit
ipra_subst rawClock [GaussianFastValueCut.subst_exponent]
ipra_subst defectCost [PrincipalWeightRatioError.ratioCost]
ipra_subst regularizingFactor [GaussianDominantPairAlgebra.subst_radiusPoint]

private def paymentBody : PTm 2 :=
  let row (j : Fin 8) := at1 (projections 8 j) (var 1 : PTm 2)
  payment (row 0+var 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6) (row 7)

private theorem payment_at (H a b tpos tneg den B t i : PTm n) :
    Γ ⊢[PRAAx] inst2 paymentBody i (pack ![H,a,b,tpos,tneg,den,B,t]) ≐ payment (H+i) a b tpos tneg den B t := by
  let xs : Fin 8 → PTm n := ![H,a,b,tpos,tneg,den,B,t]
  have field (j : Fin 8) : Γ ⊢[PRAAx] at1 (projections 8 j) (pack xs) ≐ xs j := projections_pack xs j
  simp only [paymentBody, inst2, subst_payment, PTm.subst_add, at1_subst, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (payment (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [congrAdd (field 0) (.eqRefl i), field 1, field 2, field 3, field 4, field 5, field 6, field 7] using [xs]

def windowBudget (H V a b tpos tneg den B t : PTm n) : PTm n :=
  finiteMaximum paymentBody V (pack ![H,a,b,tpos,tneg,den,B,t])

@[simp] theorem subst_windowBudget {m : ℕ} (σ : Fin n → PTm m) (H V a b tpos tneg den B t : PTm n) :
    Syn.subst σ (windowBudget H V a b tpos tneg den B t) =
      windowBudget (Syn.subst σ H) (Syn.subst σ V) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ tpos)
        (Syn.subst σ tneg) (Syn.subst σ den) (Syn.subst σ B) (Syn.subst σ t) := by
  simp only [windowBudget, subst_finiteMaximum, subst_pack]
  apply congrArg (fun xs : Fin 8 → PTm m => finiteMaximum paymentBody (Syn.subst σ V) (pack xs))
  funext j
  fin_cases j <;> rfl

theorem payment_le (H V a b tpos tneg den B t i : PTm n) (hi : Γ ⊢[PRAAx] lt i V) :
    Γ ⊢[PRAAx] le (payment (H+i) a b tpos tneg den B t) (windowBudget H V a b tpos tneg den B t) :=
  le_congr (payment_at H a b tpos tneg den B t i) (.eqRefl _) (finiteMaximum_at paymentBody hi)

def phaseClock (H V a b tpos tneg den B d t : PTm n) : PTm n :=
  d*t+binaryLength (windowBudget H V a b tpos tneg den B t)

theorem phase_clock_floor (H V a b tpos tneg den B d t : PTm n) :
    Γ ⊢[PRAAx] le (d*t) (phaseClock H V a b tpos tneg den B d t) :=
  le_add_right _ _

theorem window_paid (H V a b tpos tneg den B d t : PTm n) :
    Γ ⊢[PRAAx] le (windowBudget H V a b tpos tneg den B t) (unit (phaseClock H V a b tpos tneg den B d t)) :=
  le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left _ _))

theorem window_defects (H V K p a b tpos tneg den A z B d t : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (d*t)) H) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hd : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hp : Γ ⊢[PRAAx] le (windowBudget H V a b tpos tneg den B t) (unit p)) :
    Γ ⊢[PRAAx] defects H V K p a b tpos tneg den A z (defectCost B) (unit (d*t)*unit t) := by
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s V) :: Γ.map Fm.shift
  have pay : Δ ⊢[PRAAx] le (windowBudget (s H) (s V) (s a) (s b) (s tpos) (s tneg) (s den) (s B) (s t))
      (unit (s p)) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, subst_windowBudget, subst_unit] using hp.shift.wk
  have ht' : Δ ⊢[PRAAx] le (unit (s d*s t)) (s H) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, subst_unit] using hH.shift.wk
  have hB' : Δ ⊢[PRAAx] le (num 10*s B) (s H) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num] using hB.shift.wk
  have hs' : Δ ⊢[PRAAx] bounded (coordinate (s a) (s b) (s tpos) (s tneg) (s den)) (s B) one := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_bounded, subst_coordinate, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have hz' : Δ ⊢[PRAAx] qadd (regularizingFactor (s A) (s z)) qone ≐ coordinate (s a) (s b) (s tpos) (s tneg) (s den) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, Fm.subst_eq, GaussianRationalHorner.subst_qadd,
      subst_regularizingFactor, subst_qone, subst_coordinate] using hz.shift.wk
  have hab' : Δ ⊢[PRAAx] le (s b) (s d*s a) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, PTm.subst_mul] using hab.shift.wk
  have hk' : Δ ⊢[PRAAx] le (rawClock (s p) (s b)) (s K) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, subst_rawClock] using hK.shift.wk
  have e := raw_defect (s H+i) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s A) (s z) (s B) (s d) (s t)
    (le_trans ht' (le_add_right _ _)) (le_trans hB' (le_add_right _ _)) hs' hz'
    (Order.shift_one_le hd).wk (Order.shift_one_le hb).wk hab' hk'
    (le_trans (payment_le (s H) (s V) (s a) (s b) (s tpos) (s tneg) (s den) (s B) (s t) i Prf.hyp0) pay)
  simpa only [defects, Δ, s, i, Syn.shift, subst_unit, subst_defectCost, PTm.subst_mul] using e

/-- A common clock chosen for any collection of bands also pays this
band once it dominates the computed phase and root precisions. -/
theorem band_at_later (q H L K p a b tpos tneg den R d t S A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R H) (ht : Γ ⊢[PRAAx] le (unit (d*t)) H)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t)))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (hp : Γ ⊢[PRAAx] le (phaseClock H (q*L) a b tpos tneg den B d t) p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (H+q*L) q K p a b tpos tneg den A z)
      (rawCorrected H q K p a b tpos tneg den A z)
      (C*(two*(q*two)*(num 3+S*(num 9*R+two)))+S*defectCost B) (unit t) := by
  have floor := le_trans (phase_clock_floor H (q*L) a b tpos tneg den B d t) hp
  have paid := le_trans (window_paid H (q*L) a b tpos tneg den B d t)
    (GaussianExponentialReference.unit_monotone hp)
  exact regularized_band q H L K p a b tpos tneg den R d t S A z C (defectCost B) hq hb hab hd hR hRs ht hL floor hC
    (window_defects H (q*L) K p a b tpos tneg den A z B d t ht hB hs
      (chart_coordinate A a b tpos tneg den z hA hz) hd hb hab hK paid)

/-- The computed clocks certify the original pole-corrected principal
fold throughout one band, on the exact chart at the given query. -/
theorem scheduled_band (q H L a b tpos tneg den R d t S A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R H) (ht : Γ ⊢[PRAAx] le (unit (d*t)) H)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t)))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den) :
    let p := phaseClock H (q*L) a b tpos tneg den B d t
    let K := rawClock p b
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (H+q*L) q K p a b tpos tneg den A z)
      (rawCorrected H q K p a b tpos tneg den A z)
      (C*(two*(q*two)*(num 3+S*(num 9*R+two)))+S*defectCost B) (unit t) := by
  let p := phaseClock H (q*L) a b tpos tneg den B d t
  let K := rawClock p b
  exact band_at_later q H L K p a b tpos tneg den R d t S A z C B hq hb hab hd hR hRs ht hL hC hB hs hA hz
    (le_refl p) (le_refl K)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedBandSchedule
