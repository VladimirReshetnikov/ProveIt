import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeOrder
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper

/-! Dyadic variation of the report's rounded precision-sixteen charge. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact quotient transport of an integral increment across different native factorials. -/
theorem rounded_charge_increment (q j k v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hjk : Γ ⊢[PRAAx] le j k)
    (interval : let N := chargeDenominator*chargeArgument q j
      let M := chargeDenominator*chargeArgument q k
      Γ ⊢[PRAAx] le (S M (fact M)) (S N (fact M)+v*fact M)) :
    Γ ⊢[PRAAx] le (chargeNumerator q k) (chargeNumerator q j+chargeDenominator*v) := by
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
  have hb : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have hn : Γ ⊢[PRAAx] le one (chargeArgument q j) := positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 1599)) hq) hb) hb
  have hN : Γ ⊢[PRAAx] le Q N := le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hn)
  have hjk' := add_le_add_right (num 8) hjk
  have hNM : Γ ⊢[PRAAx] le N M := mul_le_mul_left Q
    (Common.mul_le_mul (mul_le_mul_left (num 1600*q) hjk') hjk')
  have hM := le_trans hN hNM
  have lo := eq_add_of_le (S_mono F hN)
  have hi := eq_add_of_le (S_mono G hM)
  have scaleLo : Γ ⊢[PRAAx] F*S Q G ≐ G*S Q F := S_denom hN hNM
  have scaleHi : Γ ⊢[PRAAx] F*S N G ≐ G*S N F := S_denom (le_refl N) hNM
  have earlier : Γ ⊢[PRAAx] F*S N G ≐ G*d+F*B :=
    scaleHi.eqTrans ((congrMul (.eqRefl _) lo).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] G*(S Q F+d) ≐ G*d+G*S Q F).eqTrans
        (congrAdd (.eqRefl _) scaleLo.eqSymm)))
  have later : Γ ⊢[PRAAx] F*S M G ≐ F*e+F*B :=
    (congrMul (.eqRefl _) hi).eqTrans (by dsimp only [B]; ipra_ring)
  have rhs : Γ ⊢[PRAAx] F*(S N G+v*G) ≐ (G*d+v*(F*G))+F*B :=
    ((by ipra_ring : Γ ⊢[PRAAx] F*(S N G+v*G) ≐ F*S N G+v*(F*G)).eqTrans
      ((congrAdd earlier (.eqRefl _)).eqTrans (by ipra_ring)))
  have gap : Γ ⊢[PRAAx] le (F*e) (G*d+v*(F*G)) :=
    le_of_add_le_add_right (c := F*B) (le_congr later rhs (mul_le_mul_left F interval))
  have cross : Γ ⊢[PRAAx] le (D*(Q*V)) (E*(Q*U)+(D*E)*(Q*v)) := by
    change Γ ⊢[PRAAx] le ((Q*F)*(Q*(Q*e+G))) ((Q*G)*(Q*(Q*d+F))+((Q*F)*(Q*G))*(Q*v))
    exact le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right (Q*Q*F*G) (mul_le_mul_left (Q*Q*Q) gap))
  have hD := Common.pos_of_one_le (denominator_positive q j Q hQ)
  have hE := Common.pos_of_one_le (denominator_positive q k Q hQ)
  have lower : Γ ⊢[PRAAx] le (D*(E*b)) (E*(Q*U)+(D*E)*(Q*v)) :=
    le_trans (mul_le_mul_left D (Division.mul_quo_le hE)) cross
  have higher : Γ ⊢[PRAAx] lt (E*(Q*U)+(D*E)*(Q*v)) (E*(D*succ a)+(D*E)*(Q*v)) :=
    le_congr (succ_add _ _) (.eqRefl _) (add_le_add_right ((D*E)*(Q*v))
      (Order.mul_lt_mul_left (Common.one_le_of_pos hE) (Division.lt_mul_succ_quo hD)))
  have quot : Γ ⊢[PRAAx] lt b (succ (a+Q*v)) := Order.lt_of_mul_lt_mul_left
    (lt_congr (by ipra_ring) (by ipra_ring) (lt_of_le_of_lt lower higher) :
      Γ ⊢[PRAAx] lt ((D*E)*b) ((D*E)*succ (a+Q*v)))
  exact le_congr (.eqRefl _) (succ_add a (Q*v)).eqSymm
    (Order.succ_le_succ (Common.le_of_lt_succ quot))

/-- Each doubling in height costs at most two units of the original charge. -/
theorem rounded_charge_dyadic_increment (q j k r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hjk : Γ ⊢[PRAAx] le j k) (height : Γ ⊢[PRAAx] le (k+num 8) (unit r*(j+num 8))) :
    Γ ⊢[PRAAx] le (chargeNumerator q k) (chargeNumerator q j+num 32*r) := by
  let Q : PTm n := chargeDenominator
  let N := Q*chargeArgument q j
  let M := Q*chargeArgument q k
  let F := fact M
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_succ (num 15)
  have hj : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ hQ (positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 1599)) hq) hj) hj)
  have bound : Γ ⊢[PRAAx] le M (N*unit (two*r)) := by
    have sq : Γ ⊢[PRAAx] unit r*unit r ≐ unit (two*r) :=
      ((Common.pw_two (unit r)).eqSymm.eqTrans (pw_pow two r two)).eqTrans
        (congrAp2 powF (mul_comm _ _) (.eqRefl two))
    have geom := mul_le_mul_left (Q*(num 1600*q)) (sq_le_sq height)
    exact le_congr (by dsimp only [M,chargeArgument]; ipra_ring)
      ((by dsimp only [N,chargeArgument]; ipra_ring : Γ ⊢[PRAAx]
        (Q*(num 1600*q))*((unit r*(j+num 8))*(unit r*(j+num 8))) ≐ N*(unit r*unit r)).eqTrans
        (congrMul (.eqRefl _) sq)) geom
  have interval : Γ ⊢[PRAAx] le (S M F) (S N F+(two*r)*F) :=
    le_trans (S_mono F bound) (RationalHarmonicDyadicUpper.offset_dyadic N (two*r) F hN)
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (by dsimp only [chargeDenominator]; ipra_ring))
    (rounded_charge_increment q j k (two*r) hq hjk interval)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeVariation
