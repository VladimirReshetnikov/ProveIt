import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportDyadicSuffixFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootNativeBudget

/-! The original principal crossed-root harmonic allowance in object iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportHarmonicBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open RetainedLeftBinWeights (weightNumerator weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeNumerator chargeDenominator subst_chargeNumerator charge_body_at)
open RetainedLeftWeightedScore (weightedChargeMass weightedChargeBody weighted_charge_at)
open RetainedReportChargeOrder (rounded_charge_mono)
open RetainedReportWeightedHead (weightBody weight_body_at head_weight_before_le report_head_clock)
open RetainedReportTailWeights (tailWeight dyadic_tail_weight)
open RetainedReportDyadicLevel (level charge_by_level)
open RetainedReportDyadicSuffixFubini (grid grid_paid row_covers)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_dyadic_guards report_width_squared)
open RetainedReportChargeDyadic (transition_charge_at_report_clock)
open RetainedCrossedRootNativeBudget (harmonicBudget nativeRootNorm principal_residue_native_constant)
open RetainedCrossedRootRounding (paidPrecisionAt)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open RetainedCrossedRootBin (realCut)
open RetainedInteriorRootSquare (strictInterior)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Total weight on the literal finite report up to `J`, including its zero-bin term. -/
theorem total_weight_le (J H r : PTm n) (hH : Γ ⊢[PRAAx] le (num 5) H)
    (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (ap2 (sumF weightBody) (succ J) (pairT J H)) ((num 15+two*r)*weightDenominator J) := by
  let M := succ J
  let D := weightDenominator J
  let x := pairT J H
  refine .orE (lt_or_le H M) ?_ ?_
  · let Δ := lt H M :: Γ
    let N := monus M H
    have split : Δ ⊢[PRAAx] M ≐ H+N := eq_add_of_le (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt H M))
    have head := head_weight_before_le J H H r (le_trans (Common.one_le_succ (num 4)) hH.wk)
      (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt H M)) (le_refl H) hr.wk
    have power : Δ ⊢[PRAAx] unit zero ≐ one := pw_zero two
    have start : Δ ⊢[PRAAx] unit zero*H ≐ H := (congrMul power (.eqRefl H)).eqTrans (one_mul H)
    have offset : Δ ⊢[PRAAx] tailWeight J H (unit zero*H) N ≐ tailWeight J H H N :=
      congrAp2 (sumF (offB weightBody)) (.eqRefl N) (congrPairT start (.eqRefl x))
    have tail : Δ ⊢[PRAAx] le (tailWeight J H H N) (num 5*D) :=
      le_congr ((congrMul power offset).eqTrans (one_mul _)) (.eqRefl _)
        (dyadic_tail_weight J H zero N hH.wk)
    exact le_congr (((congrAp2 (sumF weightBody) split (.eqRefl x)).eqTrans (sum_split weightBody H N x)).eqSymm)
      (by ipra_ring) (add_le_add₂ head tail)
  · have head := head_weight_before_le J H M r (Common.one_le_succ J) (le_refl M) Prf.hyp0 hr.wk
    exact le_trans head (le_congr (add_zero _) (by ipra_ring)
      (add_le_add_left ((num 10+two*r)*D) (zero_le (num 5*D))))

/-- Every charge is paid by the transition charge and the original dyadic suffix columns. -/
theorem weighted_charge_le (q J H r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (num 5) H) (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (weightedChargeMass chargeBody J H q)
      (weightDenominator J*((num 15+two*r)*chargeNumerator q H+num 320)) := by
  let M := succ J
  let D := weightDenominator J
  let x := pairT J H
  let f := weightedChargeBody chargeBody
  let C := chargeNumerator q H
  have folded := sum_scaled_le_weighted_pair (Γ := Γ) f weightBody (oB grid) one C (num 32)
    (pairT x q) x (pairT M x) M
  have aggregate : Γ ⊢[PRAAx] le (weightedChargeMass chargeBody J H q)
      (C*ap2 (sumF weightBody) M x+num 32*ap2 (sumF (oB grid)) M (pairT M x)) := by
    refine le_congr (one_mul _) (.eqRefl _) (folded (.allI (.impI ?_)))
    simp only [x,M,C,Syn.shift,subst_pairT,subst_chargeNumerator,PTm.subst_num,one,PTm.subst_succ,PTm.subst_zero]
    let s (a : PTm n) := Syn.shift a
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (s J)) :: Γ.map Fm.shift
    let W := weightNumerator (s J) (s H) j
    let C₀ := chargeNumerator (s q) (s H)
    let Cj := chargeNumerator (s q) j
    let Row := ap2 (sumF (rowB grid)) (succ (s J)) (pairT j (pairT (s J) (s H)))
    have before : Δ ⊢[PRAAx] lt j (succ (s J)) := Prf.hyp0
    have hq' := (Order.shift_one_le hq).wk (ψ := lt j (succ (s J)))
    have hH' := (Order.shift_one_le (le_trans (Common.one_le_succ (num 4)) hH)).wk (ψ := lt j (succ (s J)))
    have left := (weighted_charge_at (Γ := Δ) chargeBody (s J) (s H) (s q) j).eqTrans
      (congrMul (.eqRefl _) (charge_body_at (s q) j))
    have read := weight_body_at (Γ := Δ) (s J) (s H) j
    have row := oB_at (Γ := Δ) grid j (succ (s J)) (pairT (s J) (s H))
    have pointwise : Δ ⊢[PRAAx] le (W*Cj) (C₀*W+num 32*Row) := by
      refine .orE (lt_or_le j (s H)) ?_ ?_
      · have mono := rounded_charge_mono (s q) j (s H) hq'.wk (le_of_lt Prf.hyp0)
        exact le_trans (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left W mono)) (le_add_right _ _)
      · have grow := charge_by_level (s q) (s H) j hq'.wk hH'.wk Prf.hyp0
        have mass := row_covers (Γ := le (s H) j :: Δ) (s J) (s H) j hH'.wk (Common.le_of_lt_succ before.wk)
        exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left W grow))
          (add_le_add_left (C₀*W) (mul_le_mul_left (num 32) mass))
    have out := le_congr ((congrMul (.eqRefl one) left).eqTrans (one_mul _)).eqSymm
      (congrAdd (congrMul (.eqRefl C₀) read.eqSymm) (congrMul (.eqRefl (num 32)) row.eqSymm)) pointwise
    simpa only [s,j,f,C₀,one,Δ,Syn.shift] using out
  have mainTerm := mul_le_mul_left C (total_weight_le J H r hH hr)
  have suffixTerm := mul_le_mul_left (num 32) (grid_paid J H hH)
  exact le_trans aggregate (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ mainTerm suffixTerm))

private theorem report_clock_eight (n₀ : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀) :
    Γ ⊢[PRAAx] le (num 8) (reportLT n₀) := by
  let T := reportLT n₀
  let X := two*n₀
  have input : Γ ⊢[PRAAx] le (num 200) X := le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hn)
  have hX : Γ ⊢[PRAAx] le (num 100) X := le_trans (le_of_eq_add (d := num 100) (by ipra_ring)) input
  have lower : Γ ⊢[PRAAx] le (num 200) (unit T) :=
    le_trans input (report_dyadic_guards n₀ X hX (le_refl X)).andE₂.andE₁
  refine .orE (lt_or_le T (num 8)) ?_ Prf.hyp0
  have hi : lt T (num 8) :: Γ ⊢[PRAAx] le (unit T) (num 128) :=
    le_congr (.eqRefl _) (pw_numeral 2 7) (pw_le_pw_exp Common.one_le_two (Common.le_of_lt_succ Prf.hyp0))
  have bad : lt T (num 8) :: Γ ⊢[PRAAx] lt (num 128) (num 200) :=
    le_of_eq_add (d := num 71) (by ipra_ring)
  exact le_lt_absurd _ (le_trans lower.wk hi) bad

/-- The exact weighted charge satisfies the harmonic premise for the native constant 323. -/
theorem harmonic_budget_at_report_clock (q n₀ y J : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q)
    (hqn : Γ ⊢[PRAAx] le q n₀) :
    Γ ⊢[PRAAx] harmonicBudget q J (reportHT y) (reportLT n₀) := by
  let T := reportLT n₀
  let H := reportHT y
  let D := weightDenominator J
  let r := succ (quo T two)
  have clock := report_head_clock n₀ y hy hyn
  have cap := weighted_charge_le q J H r hq (le_trans
    (le_of_eq_add (d := num 5) (by ipra_ring)) (report_width_squared y hy).andE₁) clock.andE₁
  have factor : Γ ⊢[PRAAx] le (num 15+two*r) (num 17+T) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 15) clock.andE₂)
  have charge := transition_charge_at_report_clock q n₀ y hn hy hyn hq hqn
  have whole : Γ ⊢[PRAAx] le (weightedChargeMass chargeBody J H q) (D*((num 17+T)*(num 48*T+two)+num 320)) :=
    le_trans cap (mul_le_mul_left D (add_le_add_right (num 320) (Common.mul_le_mul factor charge)))
  let t := monus T (num 8)
  have expand : Γ ⊢[PRAAx] T ≐ num 8+t := eq_add_of_le (report_clock_eight n₀ hn)
  have arithmetic : Γ ⊢[PRAAx] le (num 352*((num 17+T)*(num 48*T+two)+num 320))
      (num 3649*chargeDenominator*(T*T)) := by
    let v := num 8+t
    let gap := num 227136+num 375872*t+num 41488*(t*t)
    refine le_of_eq_add (d := gap) ?_
    have L : Γ ⊢[PRAAx] num 3649*chargeDenominator*(T*T) ≐ num 3649*chargeDenominator*(v*v) :=
      congrMul (.eqRefl _) (congrMul expand expand)
    have R : Γ ⊢[PRAAx] num 352*((num 17+T)*(num 48*T+two)+num 320)+gap ≐
        num 352*((num 17+v)*(num 48*v+two)+num 320)+gap :=
      congrAdd (congrMul (.eqRefl _) (congrAdd (congrMul (congrAdd (.eqRefl _) expand)
        (congrAdd (congrMul (.eqRefl _) expand) (.eqRefl _))) (.eqRefl _))) (.eqRefl _)
    have middle : Γ ⊢[PRAAx] num 3649*chargeDenominator*(v*v) ≐
        num 352*((num 17+v)*(num 48*v+two)+num 320)+gap := by
      dsimp only [v,gap,chargeDenominator]
      ipra_ring
    exact L.eqTrans (middle.eqTrans R.eqSymm)
  exact le_trans (mul_le_mul_left (num 352) whole)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left D arithmetic))

/-- The original principal residue pays the native constant with its harmonic allowance computed in iPRA. -/
theorem principal_residue_at_report_clock (p r n₀ y q J L S X U : PTm n)
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) r q J y h h R) p) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold p y h J S X U R) y T) := by
  intro h T R s i z hit strict cut hp
  exact principal_residue_native_constant p r n₀ y q J L S X U hy hyn hq hL hS hX hU strict cut hp
    (harmonic_budget_at_report_clock q n₀ y J hn hy hyn hq hqn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportHarmonicBudget
