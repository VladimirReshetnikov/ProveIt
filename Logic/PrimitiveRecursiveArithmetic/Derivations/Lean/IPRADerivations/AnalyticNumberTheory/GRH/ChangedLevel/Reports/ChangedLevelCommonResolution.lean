import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelUniformStoredMargin
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! A single report resolution pays the stored Taylor margin at every
positive divisor and every report center up to the inflated center. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonResolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le' dvd_self')
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalHorner (positive_product)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples)
open ChangedLevelStoredMargin (denominator numerator strip productInputAt)
open ChangedLevelUniformStoredError (cost)
open GeneratedChangedLevelMargin (threshold_of_margin)
open PrincipalRightGridFormula (samplingPrecisionT)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (blockSize innerNumerator outerNumerator magnitude)
open RetainedTaylorUniformValueBound (cap)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This uses the inflated level and the maximal report center to pay
the same clock for the entire divisor family. -/
def resolution (Q K B P : PTm n) : PTm n :=
  ChangedLevelUniformStoredMargin.resolution Q Q K B P

theorem resolution_positive (Q K B P : PTm n) : Γ ⊢[PRAAx] le one (resolution Q K B P) :=
  le_trans (unit_positive (ChangedLevelUniformStoredMargin.stage Q Q K B P)) (le_add_right _ _)

private theorem anchor_mono {J K : PTm n} (h : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (anchor J) (anchor K) :=
  mul_le_mul_left _ (pw_le_pw two (add_le_add_right (num 12) h))

private theorem cap_mono {q Q J K : PTm n} (hq : Γ ⊢[PRAAx] le q Q) (hJ : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (cap q J) (cap Q K) := by
  have ha := anchor_mono hJ
  have hblock : Γ ⊢[PRAAx] le (blockSize J) (blockSize K) := mul_le_mul_left _ ha
  have ho : Γ ⊢[PRAAx] le (outerNumerator J) (outerNumerator K) :=
    Order.succ_le_succ (Order.monus_le_of_le_add (le_trans hblock (Common.le_add_monus _ _)))
  have hm : Γ ⊢[PRAAx] le (magnitude q J) (magnitude Q K) :=
    le_mul_mono (mul_le_mul_left _ (Order.succ_le_succ hq)) (pw_le_pw two (Order.succ_le_succ ha))
  exact le_mul_mono hm ho

private theorem radius_eq (q Q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] ChangedLevelCorrectionName.radius q (quo Q q) ≐ ChangedLevelCorrectionName.radius Q (quo Q Q) := by
  have h := (eq_of_dvd' hq hd).eqSymm.eqTrans (eq_of_dvd' hQ (dvd_self' hQ))
  exact congrAp2 powF (congrSucc h) (.eqRefl _)

/-- The divisor's exact uniform error cost is paid by the inflated cost
at any larger report center. The Euler correction cap has the same
exponent on both sides. -/
theorem cost_le (q Q J K : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] dvd q Q) (hJK : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (cost q Q J) (cost Q Q K) := by
  have hqp := Common.pos_of_one_le hq
  have hQp := Common.pos_of_one_le hQ
  have hcap := cap_mono (dvd_le' hqp hd hQp) hJK
  have hrad := radius_eq q Q hqp hQp hd
  have hR : Γ ⊢[PRAAx] le (ChangedLevelCorrectionName.radius q (quo Q q))
      (ChangedLevelCorrectionName.radius Q (quo Q Q)) :=
    le_congr (.eqRefl _) hrad (le_refl _)
  have hmain := add_le_add₂ (add_le_add_left (num 3) (mul_le_mul_left (num 3) hR))
    (mul_le_mul_left two hcap)
  exact add_le_add₂ hmain (mul_le_mul_right (ChangedLevelStoredEulerCorrection.cost Q) hcap)

private theorem binary_length_le {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) := by
  refine .orE (lt_or_le (binaryLength y) (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x (binaryLength y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct y).andE₁))

/-- Sampling the common resolution pays the Taylor stage for each
divisor and each smaller center. -/
theorem stage_paid (q Q J K B P : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] dvd q Q) (hJK : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (ChangedLevelUniformStoredMargin.stage q Q J B P)
      (samplingPrecisionT (resolution Q K B P)) := by
  let V := denominator Q B P
  have hW := cost_le q Q J K hq hQ hd hJK
  have hV : Γ ⊢[PRAAx] le (V*cost q Q J*cost q Q J) (V*cost Q Q K*cost Q Q K) :=
    le_mul_mono (mul_le_mul_left V hW) hW
  have hp : Γ ⊢[PRAAx] le (ChangedLevelUniformStoredMargin.precision q Q J B P)
      (ChangedLevelUniformStoredMargin.precision Q Q K B P) :=
    add_le_add_left (num 23) (binary_length_le hV)
  exact le_trans (add_le_add_right (num 543) hp)
    (ChangedLevelUniformStoredMargin.stage_paid Q Q K B P)

private theorem sampling_precision_le {D E : PTm n} (h : Γ ⊢[PRAAx] le D E) :
    Γ ⊢[PRAAx] le (samplingPrecisionT D) (samplingPrecisionT E) := by
  have cut : Γ ⊢[PRAAx] le (monus D one) (monus E one) :=
    Order.monus_le_of_le_add (le_trans h (Common.le_add_monus E one))
  exact add_le_add_left two (binary_length_le (add_le_add_left two cut))

/-- Any shared resolution above the computed floor pays both sampling
stages and the actual squared threshold. -/
theorem stored_threshold_at (q Q ordinal J K S H i j A B P T D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hs : Γ ⊢[PRAAx] strip J K S H i j)
    (hD : Γ ⊢[PRAAx] le (resolution Q K B P) D)
    (hprod : Γ ⊢[PRAAx] productInputAt Q K (samplingPrecisionT D)
      (centeredVertex K S H i j) A B P T) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D))
      (entry (samples q J (samplingPrecisionT D) (centeredVertex J S H i j)) (succ ordinal)) := by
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
  have hVD : Γ ⊢[PRAAx] le V D := le_trans (le_add_left V _) hD
  have hpos : Γ ⊢[PRAAx] le one D := le_trans hV hVD
  have pay : Γ ⊢[PRAAx] le V ((D*D)*U) := le_trans hVD
    (le_congr (by ipra_ring) (.eqRefl _) (le_mul_mono (mul_le_mul_left D hpos) hU))
  have paid := le_trans (stage_paid q Q J K B P hq hQ hd hJK) (sampling_precision_le hD)
  have margin := ChangedLevelUniformStoredMargin.stored_margin q Q ordinal J K k k S H i j A B P T
    hq hQ hd ho hs paid paid hprod
  exact threshold_of_margin _ U V D hV hpos margin pay

/-- The actual stored divisor row clears the threshold at the common resolution. -/
theorem stored_threshold (q Q ordinal J K S H i j A B P T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hJK : Γ ⊢[PRAAx] le J K)
    (hs : Γ ⊢[PRAAx] strip J K S H i j)
    (hprod : Γ ⊢[PRAAx] productInputAt Q K (samplingPrecisionT (resolution Q K B P))
      (centeredVertex K S H i j) A B P T) :
    let D := resolution Q K B P
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D))
      (entry (samples q J (samplingPrecisionT D) (centeredVertex J S H i j)) (succ ordinal)) :=
  stored_threshold_at q Q ordinal J K S H i j A B P T (resolution Q K B P)
    hq hQ hd ho hJK hs (le_refl _) hprod

theorem stored_threshold_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
    (let q := var 0
     let Q := var 1
     let ordinal := var 2
     let J := var 3
     let K := var 4
     let S := var 5
     let H := var 6
     let i := var 7
     let j := var 8
     let A := var 9
     let B := var 10
     let P := var 11
     let T := var 12
     let D := resolution Q K B P
     let k := samplingPrecisionT D
     (le one q ⋏ le one Q ⋏ dvd q Q ⋏ lt ordinal (count q) ⋏ le J K) ⟶
       strip J K S H i j ⟶ productInputAt Q K k (centeredVertex K S H i j) A B P T ⟶
       rationalLE (normalize (ZT.ofNat one) (D*D))
         (entry (samples q J k (centeredVertex J S H i j)) (succ ordinal))) :=
  closeUniv 13 (.impI (.impI (.impI (stored_threshold _ _ _ _ _ _ _ _ _ _ _ _ _
    hyp2.andE₁ hyp2.andE₂.andE₁ hyp2.andE₂.andE₂.andE₁ hyp2.andE₂.andE₂.andE₂.andE₁
    hyp2.andE₂.andE₂.andE₂.andE₂ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCommonResolution
