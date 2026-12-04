import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeOrder
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper

/-! Exact weighting of the literal head below the report smoothing transition. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportWeightedHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianCoefficientNameBounds (unit)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeNumerator charge_body_at subst_chargeNumerator)
open RetainedLeftWeightedScore (weightedChargeBody weighted_charge_at)
open RetainedReportChargeOrder (rounded_charge_mono)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_width_squared report_smoothing_guards report_dyadic_guards)
open RetainedReportChargeDyadic (transition_charge_at_report_clock)
open Products (fact)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact original summands for indices strictly below the transition `H`. -/
def headMass (q J H : PTm n) : PTm n :=
  ap2 (sumF (weightedChargeBody chargeBody)) H (pairT (pairT J H) q)

def weightBody : PTm 2 := weightNumerator (fstT (var 1)) (sndT (var 1)) (var 0)

theorem weight_body_at (J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT J H) ≐ weightNumerator J H i := by
  simp only [weightBody,inst2,subst_weightNumerator,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightNumerator (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair J H,snd_pair J H,.eqRefl i] using [subst_weightNumerator]

private theorem below_weight (J H j : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hh : Γ ⊢[PRAAx] lt j H)
    (hJ : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] weightNumerator J H j ≐ (two*fact (succ J))*quo (fact (succ J)) j := by
  let F := fact (succ J)
  let q := quo F j
  have p := Common.pos_of_one_le hj
  have dv := dvd_congr_left p.eqSymm (dvd_fact (le_congr p (.eqRefl _) (le_trans hJ (le_succ_self J))))
  have clear : Γ ⊢[PRAAx] F ≐ j*q := eq_of_dvd' p dv
  have exactWeight := RetainedLeftBinWeights.weight_numerator_below J H j hj hh hJ
  have scalar : Γ ⊢[PRAAx] two*weightDenominator J ≐ (two*F)*F := by
    dsimp only [weightDenominator,F]
    ipra_ring
  have rearrange : Γ ⊢[PRAAx] (two*F)*(j*q) ≐ j*((two*F)*q) := by ipra_ring
  exact Common.mul_cancel_eq p (exactWeight.eqTrans
    (scalar.eqTrans ((congrMul (.eqRefl (two*F)) clear).eqTrans rearrange)))

/-- The original head weight is the zero-bin weight plus its exact harmonic sum. -/
theorem head_weight_exact_before (J H N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] le N H) (hJ : Γ ⊢[PRAAx] le N (succ J)) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) N (pairT J H) ≐
      num 8*weightDenominator J+(two*fact (succ J))*S (pred N) (fact (succ J)) := by
  let F := fact (succ J)
  let M := pred N
  let x := pairT J H
  have hs : Γ ⊢[PRAAx] N ≐ succ M := Common.pos_of_one_le hN
  have splitAt : Γ ⊢[PRAAx] N ≐ one+M := (hs.eqTrans (succ_eq_add_one M)).eqTrans (add_comm _ _)
  have base : Γ ⊢[PRAAx] ap2 (sumF weightBody) one x ≐ num 8*weightDenominator J :=
    (sum_singleton weightBody x).eqTrans ((weight_body_at J H zero).eqTrans
      (RetainedLeftBinWeights.weight_numerator_at_zero J H zero (.eqRefl _)))
  refine (congrAp2 (sumF weightBody) splitAt (.eqRefl x)).eqTrans ((sum_split weightBody one M x).eqTrans (congrAdd base ?_))
  refine sum_scale_bounded (offB weightBody) hB M (two*F) F (pairT one x) (.allI (.impI ?_))
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s M) :: Γ.map Fm.shift
  let F' := fact (succ (s J))
  let j := succ i
  have hs' : Δ ⊢[PRAAx] s N ≐ succ (s M) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_succ] using hs.shift.wk
  have hlt : Δ ⊢[PRAAx] lt j (s N) := lt_congr (.eqRefl _) hs'.eqSymm
    (Order.succ_le_succ (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s M)))
  have up : Δ ⊢[PRAAx] le (s N) (succ (s J)) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_le,PTm.subst_succ] using hJ.shift.wk
  have jJ := Common.le_of_lt_succ (lt_of_lt_of_le hlt up)
  have hb : Δ ⊢[PRAAx] lt j (s H) := lt_of_lt_of_le hlt (Order.shift_le hH).wk
  have jForm : Δ ⊢[PRAAx] one+i ≐ j := by dsimp only [j]; ipra_ring
  have read : Δ ⊢[PRAAx] inst2 (offB weightBody) i (pairT one (pairT (s J) (s H))) ≐
      (two*F')*inst2 hB i F' := by
    rw [inst2_h]
    exact (inst2_offB_pair weightBody i one (pairT (s J) (s H))).eqTrans
      ((congrInst2 weightBody jForm (.eqRefl _)).eqTrans ((weight_body_at (s J) (s H) j).eqTrans
        (below_weight (s J) (s H) j (Common.one_le_succ i) hb jJ)))
  simpa only [Δ,s,i,F,F',x,Syn.shift,subst_pairT,PTm.subst_mul,Products.fact,subst_ap2,
    PTm.subst_succ,PTm.subst_zero,one,two] using read

theorem head_weight_exact (J H : PTm n) (hh : Γ ⊢[PRAAx] le one H) (hJ : Γ ⊢[PRAAx] le H (succ J)) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) H (pairT J H) ≐ num 8*weightDenominator J+(two*fact (succ J))*S (pred H) (fact (succ J)) :=
  head_weight_exact_before J H H hh (le_refl H) hJ

/-- Upper bound for the original weight through any positive cutoff at or below the transition. -/
theorem head_weight_before_le (J H N r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le N (succ J))
    (hH : Γ ⊢[PRAAx] le N H) (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (ap2 (sumF weightBody) N (pairT J H)) ((num 10+two*r)*weightDenominator J) := by
  let F := fact (succ J)
  let D := weightDenominator J
  have pr : Γ ⊢[PRAAx] le (pred N) N := le_congr (.eqRefl _) (Common.pos_of_one_le hN).eqSymm (le_succ_self _)
  have mass := RationalHarmonicDyadicUpper.upper (pred N) r F (le_trans pr (le_trans hH hr))
  exact le_congr (head_weight_exact_before J H N hN hH hJ).eqSymm
    (by dsimp only [D,weightDenominator,F]; ipra_ring)
    (add_le_add_left (num 8*D) (mul_le_mul_left (two*F) mass))

private theorem head_le_transition (q J H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (headMass q J H) (chargeNumerator q H*ap2 (sumF weightBody) H (pairT J H)) := by
  let T := weightedChargeBody chargeBody
  let x := pairT (pairT J H) q
  let y := pairT J H
  let C := chargeNumerator q H
  have compare := sum_scaled_le_weighted_pair (Γ := Γ) T weightBody weightBody one C zero x y y H
  refine le_congr (one_mul _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)) (compare (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s H) :: Γ.map Fm.shift
  have hq' := (Order.shift_one_le hq).wk (ψ := lt i (s H))
  have hi : Δ ⊢[PRAAx] le i (s H) := le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s H))
  have atC := rounded_charge_mono (s q) i (s H) hq' hi
  have left := (weighted_charge_at (Γ := Δ) chargeBody (s J) (s H) (s q) i).eqTrans
    (congrMul (.eqRefl _) (charge_body_at (s q) i))
  have right := weight_body_at (Γ := Δ) (s J) (s H) i
  have atWeight : Δ ⊢[PRAAx] le (inst2 T i (pairT (pairT (s J) (s H)) (s q)))
      (chargeNumerator (s q) (s H)*inst2 weightBody i (pairT (s J) (s H))) :=
    le_congr left.eqSymm ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) right.eqSymm))
      (mul_le_mul_left (weightNumerator (s J) (s H) i) atC)
  have withZeros := le_congr (one_mul _).eqSymm
    ((congrAdd (.eqRefl _) (zero_mul (inst2 weightBody i (pairT (s J) (s H))))).eqTrans (add_zero _)).eqSymm atWeight
  simpa only [s,i,x,y,C,Δ,Syn.shift,subst_pairT,subst_chargeNumerator,one,PTm.subst_succ,PTm.subst_zero] using withZeros

/-- The weighted head is bounded by the transition charge times the original harmonic head weight. -/
theorem weighted_head_le (q J H r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hh : Γ ⊢[PRAAx] le one H) (hJ : Γ ⊢[PRAAx] le H (succ J)) (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (headMass q J H) (((num 10+two*r)*weightDenominator J)*chargeNumerator q H) := by
  let C := chargeNumerator q H
  have cap := head_weight_before_le J H H r hh hJ (le_refl H) hr
  exact le_trans (head_le_transition q J H hq) (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left C cap))

/-- The report width fits the prescribed half-clock dyadic bound. -/
theorem report_head_clock (n₀ y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) :
    let H := reportHT y
    let T := reportLT n₀
    let r := succ (quo T two)
    Γ ⊢[PRAAx] le H (unit r) ⋏ le (two*r) (T+two) := by
  intro H T r
  have hTwo : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl _
  have exponents : Γ ⊢[PRAAx] le (succ T) (two*r) := Division.lt_mul_succ_quo hTwo
  have upperExponent : Γ ⊢[PRAAx] le (two*r) (T+two) :=
    le_congr (mul_succ two (quo T two)).eqSymm (.eqRefl _)
      (add_le_add_right two (Division.mul_quo_le hTwo))
  have width : Γ ⊢[PRAAx] le (H*H) (two*y) := by
    refine Common.mul_cancel_le (Common.one_le_succ (num 99)) ?_
    exact le_trans (report_width_squared y hy).andE₂
      (le_of_eq_add (d := num 79*y) (by ipra_ring))
  have square : Γ ⊢[PRAAx] le (H*H) (unit r*unit r) := by
    refine le_trans width (le_trans (b := unit (succ T)) ?_ ?_)
    · exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ two T).eqSymm)
        (mul_le_mul_left two (report_dyadic_guards n₀ y hy hyn).andE₂.andE₁)
    · have squareOrder : Γ ⊢[PRAAx] le (unit (succ T)) (unit (two*r)) :=
        pw_le_pw_exp Common.one_le_two exponents
      have squareForm : Γ ⊢[PRAAx] unit (two*r) ≐ unit r*unit r :=
        (congrAp2 powF (mul_comm _ _) (.eqRefl two)).eqTrans
          ((pw_pow two r two).eqSymm.eqTrans (Common.pw_two (unit r)))
      exact le_congr (.eqRefl _) squareForm squareOrder
  have hr : Γ ⊢[PRAAx] le H (unit r) :=
    LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared.pw_le_cancel (le_congr (Common.pw_two H).eqSymm (Common.pw_two (unit r)).eqSymm square)
  exact .andI hr upperExponent

/-- The exact weighted head bound at the report's width and binary clock. -/
theorem weighted_head_at_report_clock (q n₀ y J : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hJ : Γ ⊢[PRAAx] le (reportHT y) (succ J)) :
    let H := reportHT y
    let T := reportLT n₀
    Γ ⊢[PRAAx] le (headMass q J H) (((num 12+T)*weightDenominator J)*(num 48*T+two)) := by
  intro H T
  let r := succ (quo T two)
  have clock := report_head_clock n₀ y hy hyn
  have hr : Γ ⊢[PRAAx] le H (unit r) := clock.andE₁
  have upperExponent : Γ ⊢[PRAAx] le (two*r) (T+two) := clock.andE₂
  have head := weighted_head_le q J H r hq (report_smoothing_guards y hy).andE₁ hJ hr
  have factor : Γ ⊢[PRAAx] le (num 10+two*r) (num 12+T) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 10) upperExponent)
  exact le_trans head (Common.mul_le_mul
    (mul_le_mul_right (weightDenominator J) factor) (transition_charge_at_report_clock q n₀ y hn hy hyn hq hqn))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportWeightedHead
