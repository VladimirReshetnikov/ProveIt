import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelUniformStoredError
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelStoredMargin
import IPRADerivations.Geometry.HypercubeSplit

/-! # One paid report resolution for the retained divisor margin -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUniformStoredMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples)
open ChangedLevelStoredMargin
  (denominator numerator strip productInputAt conclusionAt stored_margin_of_error precision_pays)
open ChangedLevelUniformStoredError (cost stored_error)
open GeneratedChangedLevelMargin (threshold_of_margin)
open PrincipalRightGridFormula (samplingPrecisionT)
open QuarticTaylorBudgets (strictBinaryLength)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (q Q J B P : PTm n) : PTm n :=
  let W := cost q Q J
  num 23+binaryLength (denominator Q B P*W*W)

def stage (q Q J B P : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.clock (precision q Q J B P)

/-- The report stage is paid by the first summand. The squared sample
threshold is paid by the second summand. Neither depends on a vertex. -/
def resolution (q Q J B P : PTm n) : PTm n :=
  unit (stage q Q J B P)+denominator Q B P*(Q*Q)

theorem stage_paid (q Q J B P : PTm n) :
    Γ ⊢[PRAAx] le (stage q Q J B P) (samplingPrecisionT (resolution q Q J B P)) := by
  let k := stage q Q J B P
  let D := resolution q Q J B P
  have power : Γ ⊢[PRAAx] le (unit k) D := le_add_right _ _
  have paid : Γ ⊢[PRAAx] le D (unit (strictBinaryLength D)) :=
    le_trans (le_trans (Common.le_add_monus D one) (add_le_add_right _ le_one_two))
      (binary_length_correct _).andE₁
  exact le_trans (LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans power paid))
    (le_add_left (strictBinaryLength D) two)

/-- The uniform phase and Taylor cost pays the actual margin comparison
at every later pair of scheduled stages. -/
theorem stored_margin (q Q ordinal J K k l S H i j A B P T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hs : Γ ⊢[PRAAx] strip J K S H i j)
    (hk : Γ ⊢[PRAAx] le (stage q Q J B P) k)
    (hl : Γ ⊢[PRAAx] le (stage q Q J B P) l)
    (hprod : Γ ⊢[PRAAx] productInputAt Q K l (centeredVertex K S H i j) A B P T) :
    Γ ⊢[PRAAx] conclusionAt q Q ordinal J k (centeredVertex J S H i j) A B P T := by
  let r := precision q Q J B P
  let W := cost q Q J
  have hA := hprod.andE₁.andE₁
  have hT := hprod.andE₁.andE₂.andE₂.andE₂
  have hU : Γ ⊢[PRAAx] le one (numerator Q A T) :=
    positive_product _ _ (positive_product _ _ hA hA) (pw_one_le hT _)
  have hr : Γ ⊢[PRAAx] le (num 23) r := le_add_right _ _
  have err := stored_error r q Q ordinal J K k l S H i j hq hQ hd ho
    hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁
    hs.andE₂.andE₂.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₂.andE₂ hr hk hl
  exact stored_margin_of_error r q Q ordinal J K k l S H i j A B P T W hq hQ hd ho hprod
    (precision_pays (denominator Q B P) W (numerator Q A T) hU) err

/-- At the computed resolution, the actual divisor sample passes the
squared threshold of the report, given the actual inflated margin. -/
theorem stored_threshold (q Q ordinal J K S H i j A B P T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hs : Γ ⊢[PRAAx] strip J K S H i j)
    (hprod : Γ ⊢[PRAAx] productInputAt Q K (samplingPrecisionT (resolution q Q J B P))
      (centeredVertex K S H i j) A B P T) :
    let D := resolution q Q J B P
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D))
      (entry (samples q J (samplingPrecisionT D) (centeredVertex J S H i j)) (succ ordinal)) := by
  let D := resolution q Q J B P
  let k := samplingPrecisionT D
  let U := numerator Q A T
  let V := denominator Q B P*(Q*Q)
  have hA := hprod.andE₁.andE₁
  have hB := hprod.andE₁.andE₂.andE₁
  have hP := hprod.andE₁.andE₂.andE₂.andE₁
  have hT := hprod.andE₁.andE₂.andE₂.andE₂
  have hU : Γ ⊢[PRAAx] le one U :=
    positive_product _ _ (positive_product _ _ hA hA) (pw_one_le hT _)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _
    (positive_product _ _ (positive_product _ _ hB hB) (pw_one_le hP _))
    (positive_product _ _ hQ hQ)
  have hVD : Γ ⊢[PRAAx] le V D := le_add_left V _
  have hD : Γ ⊢[PRAAx] le one D := le_trans hV hVD
  have pay : Γ ⊢[PRAAx] le V ((D*D)*U) := le_trans hVD
    (le_congr (by ipra_ring) (.eqRefl _) (le_mul_mono (mul_le_mul_left D hD) hU))
  have paid := stage_paid (Γ := Γ) q Q J B P
  have margin := stored_margin q Q ordinal J K k k S H i j A B P T hq hQ hd ho hs paid paid hprod
  exact threshold_of_margin _ U V D hV hD margin pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUniformStoredMargin
