import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge

/-! Pay the original horizontal harmonic charge inside iPRA using a
finite dyadic harmonic bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChargePayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator lowerNumerator denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A linear upper bound in the report height pays its literal computed
upper logarithmic charge. -/
theorem charge_le_linear (q J : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] le (chargeNumerator q J) (num 16*((q+num 35)*J)) := by
  let P : PTm n := chargeDenominator
  let X := P*chargeArgument q J
  let F := Products.fact X
  let B := denominator q J P
  let A := upperNumerator q J P
  let J₁ := J+num 8
  let k := num 15+q+J₁+J₁
  have qBound : Γ ⊢[PRAAx] le q (pw two q) :=
    le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow q)
  have JBound : Γ ⊢[PRAAx] le J₁ (pw two J₁) :=
    le_trans (le_succ_self J₁) (RationalClosure.succ_le_two_pow J₁)
  have CBound : Γ ⊢[PRAAx] le (num 25600) (pw two (num 15)) :=
    le_congr (.eqRefl _) (pw_numeral 2 15).eqSymm
      (le_of_eq_add (d := num 7168) (by ipra_ring))
  have product := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul CBound qBound) JBound) JBound
  have XBound : Γ ⊢[PRAAx] le X (pw two k) := by
    apply le_congr ?_ ?_ product
    · unfold X P chargeDenominator chargeArgument J₁
      ipra_ring
    · exact (congrMul ((congrMul (pw_add two (num 15) q).eqSymm (.eqRefl _)).eqTrans
        (pw_add two (num 15+q) J₁).eqSymm) (.eqRefl _)).eqTrans (pw_add two _ J₁).eqSymm
  have size : Γ ⊢[PRAAx] le (S X F) (succ k*F) :=
    le_trans (LeanProofs.IPRA.AnalyticNumberTheory.SumReindex.sum_le_bound hB XBound)
      (LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.harmonic_upper (k := k) F)
  have diff : Γ ⊢[PRAAx] le (monus (S X F) (S P F)) (succ k*F) :=
    le_trans (GaussianRationalMonicReconstruction.monus_le_left _ _) size
  let C := P*succ k+one
  have scaled : Γ ⊢[PRAAx] le A (F*C) := by
    apply le_congr ?_ ?_ (add_le_add_right F (mul_le_mul_left P diff))
    · exact .eqRefl _
    · unfold C
      ipra_ring
  have dividend : Γ ⊢[PRAAx] le (P*A) (B*C) :=
    le_congr (.eqRefl _) (by change Γ ⊢[PRAAx] P*(F*C) ≐ (P*F)*C; ipra_ring) (mul_le_mul_left P scaled)
  have hBPos : Γ ⊢[PRAAx] le one B := denominator_positive q J P (Common.one_le_succ (num 15))
  have quotient : Γ ⊢[PRAAx] lt (quo (P*A) B) (succ C) :=
    Division.quo_lt_of_lt_mul (Common.pos_of_one_le hBPos)
      (lt_of_le_of_lt dividend (Order.mul_lt_mul_left hBPos (Order.lt_succ_of_le (le_refl C))))
  have rounded : Γ ⊢[PRAAx] le (chargeNumerator q J) (succ C) := quotient
  have linear : Γ ⊢[PRAAx] le (q+num 33+two*J) ((q+num 35)*J) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right (two*J) (le_congr (Common.mul_one_right _)
        (.eqRefl _) (mul_le_mul_left (q+num 33) hJ)))
  have coarse : Γ ⊢[PRAAx] le (succ C) (num 16*(q+num 33+two*J)) :=
    le_of_eq_add (d := num 14) (by unfold C P chargeDenominator k J₁; ipra_ring)
  exact le_trans rounded (le_trans coarse (mul_le_mul_left (num 16) linear))

private theorem charge_payment (q J y h C : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hh : Γ ⊢[PRAAx] le one h)
    (hC : Γ ⊢[PRAAx] le (num 4*C) (num 1000000))
    (height : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J) :
    Γ ⊢[PRAAx] le (C*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3)))
      (chargeDenominator*(h*(J*J))) := by
  let Y := y+h
  let Q := q+num 20
  let Z := pw Y (num 3)
  let V := chargeNumerator q J
  have oneQ : Γ ⊢[PRAAx] le one Q :=
    le_trans (Common.one_le_succ (num 19)) (le_add_left (num 20) q)
  have qCap : Γ ⊢[PRAAx] le (q+num 35) (two*Q) :=
    le_of_eq_add (d := q+num 5) (by unfold Q; ipra_ring)
  have charge : Γ ⊢[PRAAx] le V (num 32*Q*J) :=
    le_trans (charge_le_linear q J hJ)
      (le_congr (.eqRefl _) (by ipra_ring)
        (mul_le_mul_left (num 16) (mul_le_mul_right J qCap)))
  have pCap : Γ ⊢[PRAAx] le (Z+pw y (num 3)) (two*Z) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left Z (pw_le_pw (num 3) (le_add_right y h)))
  let B := num 4*C*Q*Z
  have arch : Γ ⊢[PRAAx] le B J := by
    have base : Γ ⊢[PRAAx] le (num 4*C*Q) (num 1000000*(Q*Q)) :=
      le_trans (mul_le_mul_right Q hC)
        (le_congr (Common.mul_one_right _) (by ipra_ring) (mul_le_mul_left (num 1000000*Q) oneQ))
    have upper := Common.mul_le_mul base (pw_le_pw (num 3) (le_add_right Y one))
    exact le_trans (le_congr (.eqRefl _) (congrMul
      (congrMul (.eqRefl _) (Common.pw_two Q).eqSymm) (.eqRefl _)) upper) height
  have numerator : Γ ⊢[PRAAx] le (C*V*(Z+pw y (num 3))) (num 16*(J*B)) :=
    le_congr (by ipra_ring) (by unfold B; ipra_ring) (mul_le_mul_left C (Common.mul_le_mul charge pCap))
  have fit : Γ ⊢[PRAAx] le (num 16*(J*B)) (chargeDenominator*(h*(J*J))) := by
    have endCap : Γ ⊢[PRAAx] le (J*B) (h*(J*J)) :=
      le_trans (mul_le_mul_left J arch)
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (J*J) hh))
    exact mul_le_mul_left (num 16) endCap
  exact le_trans numerator fit

/-- The common report height reserves at least seven eighths of the
unit budget after paying either sharp horizontal exterior fold. -/
theorem sharp_exterior_payment (q J y h : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hh : Γ ⊢[PRAAx] le one h)
    (height : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J) :
    Γ ⊢[PRAAx] le (num 8*(num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (charge_payment q J y h (num 40800) hJ hh (le_of_eq_add (d := num 836800) (by ipra_ring)) height)

open OneSidedReportScaleTerms (reportHT reportJT)

private theorem charge_payment_at_report (q y C : PTm n)
    (hh : Γ ⊢[PRAAx] le one (reportHT y)) (hC : Γ ⊢[PRAAx] le (num 4*C) (num 1000000)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (C*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3)))
      (chargeDenominator*(h*(J*J))) := by
  intro J h
  have hJ : Γ ⊢[PRAAx] le one J :=
    le_trans (le_trans (Common.one_le_succ (num 9)) (le_add_left (num 10) h)) (le_add_right _ _)
  have floor : Γ ⊢[PRAAx] le (num 1000000*pw (q+num 20) two*pw (y+h+one) (num 3)) J := by
    refine le_congr (congrMul (congrMul (pw_numeral 10 6) (.eqRefl _)) (.eqRefl _)) (.eqRefl _) ?_
    exact le_add_left _ _
  exact charge_payment q J y h C hJ hh hC floor

/-- The scheduled report uses the same paid height and smoothing width. -/
theorem sharp_exterior_payment_at_report (q y : PTm n) (hh : Γ ⊢[PRAAx] le one (reportHT y)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 8*(num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (charge_payment_at_report q y (num 40800) hh (le_of_eq_add (d := num 836800) (by ipra_ring)))

/-- The same original height pays either selected horizontal fold
within one quarter of the report's unit budget. -/
theorem selected_payment_at_report (q y : PTm n) (hh : Γ ⊢[PRAAx] le one (reportHT y)) :
    let J := reportJT q y
    let h := reportHT y
    Γ ⊢[PRAAx] le (num 4*(num 22080*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))))
      (chargeDenominator*(h*(J*J))) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (charge_payment_at_report q y (num 88320) hh (le_of_eq_add (d := num 646720) (by ipra_ring)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChargePayment
