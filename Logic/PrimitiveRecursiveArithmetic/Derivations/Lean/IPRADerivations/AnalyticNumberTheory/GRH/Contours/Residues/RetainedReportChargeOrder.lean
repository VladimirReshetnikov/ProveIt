import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeDyadic

/-! The literal rounded precision-sixteen charge is ordered across the original bins. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeOrder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GaussianRationalHorner (positive_product)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem charge_argument_positive (q j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (chargeArgument q j) := by
  have h : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  exact positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 1599)) hq) h) h

/-- Monotonicity after changing the exact factorial mesh and rounding by the original quotient. -/
theorem rounded_charge_mono (q j k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hjk : Γ ⊢[PRAAx] le j k) : Γ ⊢[PRAAx] le (chargeNumerator q j) (chargeNumerator q k) := by
  let Q : PTm n := chargeDenominator
  let N := Q*chargeArgument q j
  let M := Q*chargeArgument q k
  let F := fact N
  let G := fact M
  let B := S Q G
  let d := monus (S N F) (S Q F)
  let e := monus (S M G) (S Q G)
  let U := upperNumerator q j Q
  let V := upperNumerator q k Q
  let D := denominator q j Q
  let E := denominator q k Q
  let a := quo (Q*U) D
  let b := quo (Q*V) E
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_succ (num 15)
  have hN : Γ ⊢[PRAAx] le Q N := le_congr (Common.mul_one_right Q) (.eqRefl _)
    (mul_le_mul_left Q (charge_argument_positive q j hq))
  have hb := add_le_add_right (num 8) hjk
  have hNM : Γ ⊢[PRAAx] le N M := mul_le_mul_left Q
    (Common.mul_le_mul (mul_le_mul_left (num 1600*q) hb) hb)
  have hM := le_trans hN hNM
  have lo := eq_add_of_le (S_mono F hN)
  have hi := eq_add_of_le (S_mono G hM)
  have scaleLo : Γ ⊢[PRAAx] F*S Q G ≐ G*S Q F := S_denom hN hNM
  have scaleHi : Γ ⊢[PRAAx] F*S N G ≐ G*S N F := S_denom (le_refl N) hNM
  have gap : Γ ⊢[PRAAx] le (G*d) (F*e) := by
    have src : Γ ⊢[PRAAx] F*S N G ≐ G*d+F*B :=
      scaleHi.eqTrans ((congrMul (.eqRefl _) lo).eqTrans
        (((by ipra_ring : Γ ⊢[PRAAx] G*(S Q F+d) ≐ G*d+G*S Q F)).eqTrans
          (congrAdd (.eqRefl _) scaleLo.eqSymm)))
    have dst : Γ ⊢[PRAAx] F*S M G ≐ F*e+F*B :=
      (congrMul (.eqRefl _) hi).eqTrans (by dsimp only [B]; ipra_ring)
    exact le_of_add_le_add_right (c := F*B) (le_congr src dst (mul_le_mul_left F (S_mono G hNM)))
  have cross : Γ ⊢[PRAAx] le (E*(Q*U)) (D*(Q*V)) := by
    change Γ ⊢[PRAAx] le ((Q*G)*(Q*(Q*d+F))) ((Q*F)*(Q*(Q*e+G)))
    exact le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right (Q*Q*F*G) (mul_le_mul_left (Q*Q*Q) gap))
  have hD := Common.pos_of_one_le (denominator_positive q j Q hQ)
  have hE := Common.pos_of_one_le (denominator_positive q k Q hQ)
  have lower : Γ ⊢[PRAAx] le (E*(D*a)) (D*(Q*V)) :=
    le_trans (mul_le_mul_left E (Division.mul_quo_le hD)) cross
  have higher : Γ ⊢[PRAAx] lt (D*(Q*V)) (D*(E*succ b)) :=
    Order.mul_lt_mul_left (Common.one_le_of_pos hD) (Division.lt_mul_succ_quo hE)
  have quot : Γ ⊢[PRAAx] lt a (succ b) := Order.lt_of_mul_lt_mul_left
    (lt_congr (by ipra_ring) (by ipra_ring) (lt_of_le_of_lt lower higher) : Γ ⊢[PRAAx] lt ((D*E)*a) ((D*E)*succ b))
  exact Order.succ_le_succ (Common.le_of_lt_succ quot)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeOrder
