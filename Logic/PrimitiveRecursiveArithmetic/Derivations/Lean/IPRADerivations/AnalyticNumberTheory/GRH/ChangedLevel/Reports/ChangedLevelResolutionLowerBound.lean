import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelCommonResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm

/-! # Lower bound from the padded correction schedule -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelResolutionLowerBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_self')
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ChangedLevelCommonResolution (resolution)
open ChangedLevelStoredMargin (denominator)
open CountedGridResolutionTerm (precisionExponentT resolutionT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem correction_radius_lower (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (unit Q) (ChangedLevelCorrectionName.radius Q (quo Q Q)) := by
  let R : PTm n := ChangedLevelEulerFactorName.radius
  have three : Γ ⊢[PRAAx] le one (num 3) := Common.one_le_succ two
  have prod : Γ ⊢[PRAAx] le one (pw (num 3) (num 8)*num 3) :=
    Common.one_le_mul _ _ (pw_one_le three _) three
  have base : Γ ⊢[PRAAx] le two R :=
    le_congr (show Γ ⊢[PRAAx] one+one ≐ two by ipra_ring) (.eqRefl _) (add_le_add_left one prod)
  have hpos := Common.pos_of_one_le hQ
  have self := eq_of_dvd' hpos (dvd_self' hpos)
  have expEq : Γ ⊢[PRAAx] pw R (succ Q) ≐ ChangedLevelCorrectionName.radius Q (quo Q Q) :=
    congrAp2 powF (congrSucc self) (.eqRefl R)
  exact le_congr (.eqRefl _) expEq
    (le_trans (pw_le_pw_exp Common.one_le_two (le_succ_self Q)) (pw_le_pw (succ Q) base))

/-- The padded correction radius alone forces the common resolution to
be at least two to the inflated modulus. -/
theorem resolution_lower (Q K B P : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hB : Γ ⊢[PRAAx] le one B) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le (unit Q) (resolution Q K B P) := by
  let R := ChangedLevelCorrectionName.radius Q (quo Q Q)
  let V := denominator Q B P
  let W := ChangedLevelUniformStoredError.cost Q Q K
  let U := RetainedTaylorUniformValueBound.cap Q K
  let E := ChangedLevelStoredEulerCorrection.cost Q
  let b := binaryLength (V*W*W)
  have three : Γ ⊢[PRAAx] le one (num 3) := Common.one_le_succ two
  have times : Γ ⊢[PRAAx] le R (num 3*R) :=
    le_congr (one_mul R) (.eqRefl _) (mul_le_mul_right R three)
  have hW : Γ ⊢[PRAAx] le (unit Q) W := le_trans (correction_radius_lower Q hQ)
    (le_trans times (le_trans (le_add_left (num 3*R) _) (le_trans
      (le_add_right (num 3+num 3*R) (two*U)) (le_add_right _ (U*E)))))
  have hV : Γ ⊢[PRAAx] le one V :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hB) (pw_one_le hP _)
  have hw : Γ ⊢[PRAAx] le one W := le_trans (unit_positive Q) hW
  have input : Γ ⊢[PRAAx] le (unit Q) (V*W*W) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] one*unit Q*one ≐ unit Q) (.eqRefl _)
      (le_mul_mono (le_mul_mono hV hW) hw)
  have l : Γ ⊢[PRAAx] le (unit Q) (unit b) :=
    le_trans input (binary_length_correct (V*W*W)).andE₁
  have grow : Γ ⊢[PRAAx] le b (ChangedLevelUniformStoredMargin.stage Q Q K B P) :=
    le_trans (le_add_left b (num 23)) (le_add_right (num 23+b) (num 543))
  exact le_trans l (le_trans (pw_le_pw_exp Common.one_le_two grow) (le_add_right _ _))

/-- Below this exponent, the original counted resolution cannot pay
the current common floor, even before any Taylor value comparison. -/
theorem counted_floor_obstruction (q Q K L H B P : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hB : Γ ⊢[PRAAx] le one B) (hP : Γ ⊢[PRAAx] le one P)
    (hs : Γ ⊢[PRAAx] lt (succ (precisionExponentT q L H)) Q) :
    Γ ⊢[PRAAx] neg (le (resolution Q K B P) (resolutionT q L H)) := by
  refine .impI ?_
  have compare : _ ⊢[PRAAx] le (unit Q) (unit (succ (precisionExponentT q L H))) :=
    le_trans (resolution_lower Q K B P hQ.wk hB.wk hP.wk) Prf.hyp0
  have ex := LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le compare
  exact lt_irrefl Q .bot (lt_of_le_of_lt ex hs.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelResolutionLowerBound
