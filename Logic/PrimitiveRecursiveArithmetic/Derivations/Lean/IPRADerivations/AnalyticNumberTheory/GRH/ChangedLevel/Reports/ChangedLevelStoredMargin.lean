import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelStoredValueError
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.GeneratedChangedLevelMargin

/-!
# A scheduled pointwise margin for the actual stored divisor sample

The inflated array length is one plus the retained character count,
at every stage. This makes the margin denominator available before
choosing the stage. Its product with the square of the stored-value
error constant determines a single sufficient precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (qnormSq squaredTolerance distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianEulerCorrectionUnitSamples (unit_correction_cap)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize subst_normalize)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values samples samples_length)
open GeneratedVertexRatioMargin (product storedCap)
open GeneratedChangedLevelMargin (marginDenominator marginNumerator divisor_sample_margin)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelStoredEulerCorrection (stored)
open ChangedLevelStoredValueError (cost stored_error)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (Q B P : PTm n) : PTm n := (B*B)*pw P (count Q)

def numerator (Q A T : PTm n) : PTm n := (A*A)*pw T (count Q)

/-- The actual margin denominator is independent of the inflated sampling stage. -/
theorem denominator_at (Q K l w B P : PTm n) :
    Γ ⊢[PRAAx] marginDenominator Q K l w B P ≐ denominator Q B P :=
  congrMul (.eqRefl _) (congrAp2 powF
    ((congrPred (samples_length Q K l w)).eqTrans (pred_succ _)) (.eqRefl _))

theorem numerator_at (Q K l w A T : PTm n) :
    Γ ⊢[PRAAx] marginNumerator Q K l w A T ≐ numerator Q A T :=
  congrMul (.eqRefl _) (congrAp2 powF
    ((congrPred (samples_length Q K l w)).eqTrans (pred_succ _)) (.eqRefl _))

/-- One common requested precision for both stored values and the correction. -/
def precision (q Q ordinal J S H i j B P : PTm n) : PTm n :=
  let W := cost q Q ordinal J S H i j
  num 23+binaryLength (denominator Q B P*W*W)

def stage (q Q ordinal J S H i j B P : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.clock (precision q Q ordinal J S H i j B P)

theorem precision_pays (V W U : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    let r := num 23+binaryLength (V*W*W)
    Γ ⊢[PRAAx] le (V*(W*W)) ((unit r*unit r)*U) := by
  let x := V*W*W
  let r := num 23+binaryLength x
  have initial : Γ ⊢[PRAAx] le x (unit (binaryLength x)) := (binary_length_correct x).andE₁
  have shift : Γ ⊢[PRAAx] le (unit (binaryLength x)) (unit r) :=
    GaussianExponentialReference.unit_monotone (le_add_left (binaryLength x) (num 23))
  have grow : Γ ⊢[PRAAx] le (unit r) ((unit r*unit r)*U) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (le_mul_mono (mul_le_mul_left (unit r) (unit_positive r)) hU)
  exact le_congr (mul_assoc V W W) (.eqRefl _) (le_trans (le_trans initial shift) grow)

private theorem sample_slot (Q K l w a : PTm n) (ha : Γ ⊢[PRAAx] lt a (count Q)) :
    Γ ⊢[PRAAx] lt (succ a) (length (samples Q K l w)) :=
  lt_congr (.eqRefl _) (samples_length Q K l w).eqSymm
    ((succ_monus_succ (succ a) (count Q)).eqTrans ha)

private theorem stored_cap (r q Q ordinal S H i j : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (stored r q Q ordinal S H i j)) (normalize (ZT.ofNat (Q*Q)) one) :=
  unit_correction_cap Q _ hQ

/-- Pointwise report geometry and the two original Taylor center bounds. -/
def strip (J K S H i j : PTm n) : Fm PTm n :=
  le one S ⋏ le S (num 8*i) ⋏ le i (num 4*S) ⋏ le j (two*(S*H)) ⋏
    le H (J+num 8) ⋏ le H (K+num 8)

/-- The stored factor caps and product margin at a chosen inflated
Taylor stage and centered query. -/
def productInputAt (Q K l w A B P T : PTm n) : Fm PTm n :=
  (le one A ⋏ le one B ⋏ le one P ⋏ le one T) ⋏
    storedCap (samples Q K l w) P T ⋏
    rationalLE (squaredTolerance (two*A) B) (qnormSq (product Q K l w))

/-- The same inputs at the pointwise scheduled stage. -/
def productInput (q Q ordinal J K S H i j A B P T : PTm n) : Fm PTm n :=
  productInputAt Q K (stage q Q ordinal J S H i j B P) (centeredVertex K S H i j) A B P T

/-- The explicit squared lower bound at any paid divisor stage. -/
def conclusionAt (q Q ordinal J k v A B P T : PTm n) : Fm PTm n :=
  rationalLE (normalize (ZT.ofNat (numerator Q A T)) (denominator Q B P*(Q*Q)))
    (entry (samples q J k v) (succ ordinal))

/-- The explicit squared lower bound at the pointwise scheduled stage. -/
def conclusion (q Q ordinal J S H i j A B P T : PTm n) : Fm PTm n :=
  conclusionAt q Q ordinal J (stage q Q ordinal J S H i j B P) (centeredVertex J S H i j) A B P T

/-- Transfer the actual inflated product margin at any pair of Taylor
stages with a paid changed-level error. -/
theorem stored_margin_of_error (r q Q ordinal J K k l S H i j A B P T W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hprod : Γ ⊢[PRAAx] productInputAt Q K l (centeredVertex K S H i j) A B P T)
    (payment : Γ ⊢[PRAAx] le (denominator Q B P*(W*W)) ((unit r*unit r)*numerator Q A T))
    (err : Γ ⊢[PRAAx] distanceBounded
      (entry (values Q K l (centeredVertex K S H i j)) (succ (changedIndex q Q ordinal)))
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal)) (stored r q Q ordinal S H i j))
      W (unit r)) :
    Γ ⊢[PRAAx] conclusionAt q Q ordinal J k (centeredVertex J S H i j) A B P T := by
  let U := numerator Q A T
  let V := denominator Q B P
  let w := centeredVertex K S H i j
  let v := centeredVertex J S H i j
  let a := changedIndex q Q ordinal
  let e := stored r q Q ordinal S H i j
  let U₀ := marginNumerator Q K l w A T
  let V₀ := marginDenominator Q K l w B P
  have hB := hprod.andE₁.andE₂.andE₁
  have hP := hprod.andE₁.andE₂.andE₂.andE₁
  have hT := hprod.andE₁.andE₂.andE₂.andE₂
  have hQp := Common.pos_of_one_le hQ
  have ha := (changedIndex_live (Common.pos_of_one_le hq) hQp hd ho).andE₁
  have positiveV : Γ ⊢[PRAAx] le one V :=
    positive_product _ _ (positive_product _ _ hB hB) (pw_one_le hP _)
  have eu : Γ ⊢[PRAAx] U₀ ≐ U := numerator_at Q K l w A T
  have ev : Γ ⊢[PRAAx] V₀ ≐ V := denominator_at Q K l w B P
  have pay : Γ ⊢[PRAAx] le (V₀*(W*W)) ((unit r*unit r)*U₀) :=
    le_congr (congrMul ev.eqSymm (.eqRefl _)) (congrMul (.eqRefl _) eu.eqSymm) payment
  have squared := GaussianChangedLevelError.squared_error_of_budget _ _ W (unit r) U₀ V₀
    (unit_positive r) (le_congr (.eqRefl _) ev.eqSymm positiveV) err pay
  have lower := divisor_sample_margin Q K l w q J k v (succ a) (succ ordinal)
    A B P T (Q*Q) one e (sample_slot Q K l w a ha) (sample_slot q J k v ordinal ho)
    hB hP hT (positive_product _ _ hQ hQ) (le_refl one) hprod.andE₂.andE₁ hprod.andE₂.andE₂
    squared (stored_cap r q Q ordinal S H i j hQp)
  have read : Γ ⊢[PRAAx] normalize (ZT.ofNat (U₀*one)) (V₀*(Q*Q)) ≐
      normalize (ZT.ofNat U) (V*(Q*Q)) := by
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [(Common.mul_one_right _).eqTrans eu,congrMul ev (.eqRefl _)] using [subst_normalize,ZT.subst,ZT.ofNat]
  exact rationalLE_congr read (.eqRefl _) lower

/-- The scheduled pointwise margin follows from the actual inflated
product margin and its stored factor caps. -/
theorem stored_margin (q Q ordinal J K S H i j A B P T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hs : Γ ⊢[PRAAx] strip J K S H i j)
    (hprod : Γ ⊢[PRAAx] productInput q Q ordinal J K S H i j A B P T) :
    Γ ⊢[PRAAx] conclusion q Q ordinal J S H i j A B P T := by
  let W := cost q Q ordinal J S H i j
  let r := precision q Q ordinal J S H i j B P
  let k := stage q Q ordinal J S H i j B P
  have hA := hprod.andE₁.andE₁
  have hT := hprod.andE₁.andE₂.andE₂.andE₂
  have positiveU : Γ ⊢[PRAAx] le one (numerator Q A T) :=
    positive_product _ _ (positive_product _ _ hA hA) (pw_one_le hT _)
  have hr : Γ ⊢[PRAAx] le (num 23) r := le_add_right _ _
  have d := stored_error r q Q ordinal J K k k S H i j hq hQ hd ho
    hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁
    hs.andE₂.andE₂.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₂.andE₂ hr
    (le_refl _) (le_refl _)
  exact stored_margin_of_error r q Q ordinal J K k k S H i j A B P T W hq hQ hd ho hprod
    (precision_pays (denominator Q B P) W (numerator Q A T) positiveU) d

theorem actual_scheduled_stored_margin_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
    ((le one (var 0) ⋏ le one (var 1) ⋏ dvd (var 0) (var 1) ⋏ lt (var 2) (count (var 0))) ⟶
     strip (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
     productInput (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
       (var 9) (var 10) (var 11) (var 12) ⟶
     conclusion (var 0) (var 1) (var 2) (var 3) (var 5) (var 6) (var 7) (var 8)
       (var 9) (var 10) (var 11) (var 12)) :=
  closeUniv 13 (.impI (.impI (.impI (stored_margin _ _ _ _ _ _ _ _ _ _ _ _ _
    hyp2.andE₁ hyp2.andE₂.andE₁ hyp2.andE₂.andE₂.andE₁ hyp2.andE₂.andE₂.andE₂ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredMargin
