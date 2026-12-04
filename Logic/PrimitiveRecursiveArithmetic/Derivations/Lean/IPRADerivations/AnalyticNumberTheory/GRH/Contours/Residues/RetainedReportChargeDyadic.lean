import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation

/-! Bounds for the literal report harmonic charge at its original precision sixteen. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeDyadic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (positive_product)
open RationalHarmonicIntervalVariation (harmonic_increment)
open RetainedHorizontalReportCharge (chargeArgument upperNumerator denominator)
open RetainedLeftCommonCharge (chargeNumerator chargeDenominator)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_dyadic_guards)
open Products (fact)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cell (d F k c : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] le (num 144) (c*k)) :
    Γ ⊢[PRAAx] le (num 144*S (succ k*d) F) (num 144*S (k*d) F+c*F) := by
  let X := S (succ k*d) F
  let Y := S (k*d) F
  have kw : Γ ⊢[PRAAx] succ k*d ≐ k*d+d := (succ_mul k d)
  have kLe : Γ ⊢[PRAAx] le (k*d) (succ k*d) :=
    le_congr (.eqRefl _) kw.eqSymm (le_add_right (k*d) d)
  have delta : Γ ⊢[PRAAx] monus (succ k*d) (k*d) ≐ d :=
    (congrMonus kw (.eqRefl _)).eqTrans (add_monus' _ _)
  have row : Γ ⊢[PRAAx] le (k*X) (k*Y+F) :=
    Common.mul_cancel_le hd (le_congr (by ipra_ring)
      ((congrAdd (.eqRefl _) (congrMul delta (.eqRefl _))).eqTrans (by ipra_ring))
      (harmonic_increment (succ k*d) (k*d) F kLe))
  have sc := mul_le_mul_left (num 144) row
  have final : Γ ⊢[PRAAx] le (k*(num 144*X)) (k*(num 144*Y+c*F)) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) sc)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 144*(k*Y)) (mul_le_mul_right F hc)))
  exact Common.mul_cancel_le hk final

private theorem doubling_at_multiple_of_eight (d F : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (num 144*S (num 16*d) F) (num 144*S (num 8*d) F+num 108*F) := by
  have b₉ : Γ ⊢[PRAAx] le (num 144*S (num 9*d) F) (num 144*S (num 8*d) F+num 18*F) :=
    cell d F (num 8) (num 18) hd (Common.one_le_succ (num 7)) (le_of_eq_add (d := zero) (by ipra_ring))
  have b₁₀ : Γ ⊢[PRAAx] le (num 144*S (num 10*d) F) (num 144*S (num 9*d) F+num 16*F) :=
    cell d F (num 9) (num 16) hd (Common.one_le_succ (num 8)) (le_of_eq_add (d := zero) (by ipra_ring))
  have b₁₁ : Γ ⊢[PRAAx] le (num 144*S (num 11*d) F) (num 144*S (num 10*d) F+num 15*F) :=
    cell d F (num 10) (num 15) hd (Common.one_le_succ (num 9)) (le_of_eq_add (d := num 6) (by ipra_ring))
  have b₁₂ : Γ ⊢[PRAAx] le (num 144*S (num 12*d) F) (num 144*S (num 11*d) F+num 14*F) :=
    cell d F (num 11) (num 14) hd (Common.one_le_succ (num 10)) (le_of_eq_add (d := num 10) (by ipra_ring))
  have b₁₃ : Γ ⊢[PRAAx] le (num 144*S (num 13*d) F) (num 144*S (num 12*d) F+num 12*F) :=
    cell d F (num 12) (num 12) hd (Common.one_le_succ (num 11)) (le_of_eq_add (d := zero) (by ipra_ring))
  have b₁₄ : Γ ⊢[PRAAx] le (num 144*S (num 14*d) F) (num 144*S (num 13*d) F+num 12*F) :=
    cell d F (num 13) (num 12) hd (Common.one_le_succ (num 12)) (le_of_eq_add (d := num 12) (by ipra_ring))
  have b₁₅ : Γ ⊢[PRAAx] le (num 144*S (num 15*d) F) (num 144*S (num 14*d) F+num 11*F) :=
    cell d F (num 14) (num 11) hd (Common.one_le_succ (num 13)) (le_of_eq_add (d := num 10) (by ipra_ring))
  have b₁₆ : Γ ⊢[PRAAx] le (num 144*S (num 16*d) F) (num 144*S (num 15*d) F+num 10*F) :=
    cell d F (num 15) (num 10) hd (Common.one_le_succ (num 14)) (le_of_eq_add (d := num 6) (by ipra_ring))
  ipra_le sl b₉+sl b₁₀+sl b₁₁+sl b₁₂+sl b₁₃+sl b₁₄+sl b₁₅+sl b₁₆

private def law (r F : PTm n) : Fm PTm n := le (num 144*S (num 16*unit r) F)
  (num 144*S (num 16) F+(num 108*r)*F)

ipra_subst law [subst_unit,subst_ap2]

/-- At the exact report mesh, a dyadic harmonic interval costs at most three quarters per doubling. -/
theorem native_charge_dyadic_interval (r F : PTm n) :
    Γ ⊢[PRAAx] le (num 144*S (num 16*unit r) F) (num 144*S (num 16) F+(num 108*r)*F) := by
  change Γ ⊢[PRAAx] law r F
  let s (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (law (var 0) (s F)) := by
    ipra_qfind (le_QF _ _) [subst_law]
    · unfold law
      have eq : Γ ⊢[PRAAx] num 16*unit zero ≐ num 16 :=
        (congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)
      exact le_congr (congrMul (.eqRefl _) (congrAp2 (sumF hB) eq.eqSymm (.eqRefl _)))
        (by ipra_ring) (le_refl _)
    · let Δ := law (var 0) (s F) :: Γ.map Fm.shift
      let j : PTm (n+1) := var 0
      let d := two*unit j
      have hd : Δ ⊢[PRAAx] le one d := positive_product _ _ (Common.one_le_succ one) (unit_positive j)
      have lhs : Δ ⊢[PRAAx] num 16*d ≐ num 16*unit (succ j) :=
        ((by dsimp only [d]; ipra_ring : Δ ⊢[PRAAx] num 16*d ≐ num 16*(unit j*two)).eqTrans
          (congrMul (.eqRefl _) (pw_succ two j).eqSymm))
      have rhs : Δ ⊢[PRAAx] num 8*d ≐ num 16*unit j := by dsimp only [d]; ipra_ring
      have step : Δ ⊢[PRAAx] le (num 144*S (num 16*unit (succ j)) (s F))
          (num 144*S (num 16*unit j) (s F)+num 108*s F) :=
        le_congr (congrMul (.eqRefl _) (congrAp2 (sumF hB) lhs (.eqRefl _)))
          (congrAdd (congrMul (.eqRefl _) (congrAp2 (sumF hB) rhs (.eqRefl _))) (.eqRefl _))
          (doubling_at_multiple_of_eight d (s F) hd)
      have ih : Δ ⊢[PRAAx] law j (s F) := Prf.hyp0
      have done : Δ ⊢[PRAAx] law (succ j) (s F) := by
        unfold law at ih ⊢
        exact le_trans step (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (num 108*s F) ih))
      simpa only [s,subst_repl_shift] using done
  ipra_simpa_inst [s,subst_law] using all.allE r

/-- The rounded precision-sixteen charge stays below its base-two envelope at the literal report mesh. -/
theorem rounded_charge_dyadic_bound (q j r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] le (chargeArgument q j) (unit r)) :
    Γ ⊢[PRAAx] le (chargeNumerator q j) (num 12*r+two) := by
  let N := chargeArgument q j
  let Q := (num 16 : PTm n)
  let F := fact (Q*N)
  let a := S (Q*N) F
  let b := S Q F
  let d := monus a b
  let U := upperNumerator q j Q
  let D := denominator q j Q
  let v := quo (Q*U) D
  have hp : Γ ⊢[PRAAx] le one Q := Common.one_le_succ (num 15)
  have hb : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have hn : Γ ⊢[PRAAx] le one N := positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 1599)) hq) hb) hb
  have mono : Γ ⊢[PRAAx] le b a := S_mono F
    (le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hn))
  have ceil : Γ ⊢[PRAAx] le (num 144*a) (num 144*b+(num 108*r)*F) :=
    le_trans (mul_le_mul_left (num 144) (S_mono F (mul_le_mul_left Q hr)))
      (native_charge_dyadic_interval r F)
  have clear : Γ ⊢[PRAAx] le (num 144*d) (num 108*r*F) :=
    le_of_add_le_add_right (c := num 144*b) (le_congr
      ((congrMul (.eqRefl _) (eq_add_of_le mono)).eqTrans (by ipra_ring)) (add_comm _ _) ceil)
  have bySixteen : Γ ⊢[PRAAx] le (num 16*d) (num 12*r*F) :=
    Common.mul_cancel_le (Common.one_le_succ (num 8)) (le_congr (by ipra_ring) (by ipra_ring) clear)
  have upper : Γ ⊢[PRAAx] le U ((num 12*r+one)*F) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right F bySixteen)
  have dPos := RetainedHorizontalReportCharge.denominator_positive (Γ := Γ) q j Q hp
  have divide : Γ ⊢[PRAAx] le (D*v) (D*(num 12*r+one)) :=
    le_trans (Division.mul_quo_le (Common.pos_of_one_le dPos))
      (le_congr (.eqRefl _) (by change Γ ⊢[PRAAx] Q*((num 12*r+one)*F) ≐ (Q*F)*(num 12*r+one); ipra_ring)
        (mul_le_mul_left Q upper))
  have paid := Order.succ_le_succ (Common.mul_cancel_le dPos divide)
  exact le_congr (.eqRefl _) (by ipra_ring) paid

/-- The literal rounded charge at the smoothing transition is at most `3*T+1/8`. -/
theorem transition_charge_at_report_clock (q n₀ y : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let T := reportLT n₀
    Γ ⊢[PRAAx] le (chargeNumerator q h) (num 48*T+two) := by
  intro h T
  let t := isqrt y
  let N := n₀*n₀
  have ht : Γ ⊢[PRAAx] le (num 10) t := Isqrt.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) hy)
  have hh : Γ ⊢[PRAAx] le h (t+one) :=
    add_le_add_left t (GaussianRationalMonicReconstruction.monus_le_left _ _)
  have h9 : Γ ⊢[PRAAx] le (num 9) t := le_trans (le_succ_self (num 9)) ht
  have side : Γ ⊢[PRAAx] le (h+num 8) (two*t) := le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (num 8) hh))
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left t h9))
  have hsquare : Γ ⊢[PRAAx] le ((h+num 8)*(h+num 8)) (num 8*n₀) := by
    refine le_trans (sq_le_sq side) ?_
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 4) (le_trans (isqrt_le y) hyn))
  have small : Γ ⊢[PRAAx] le (chargeArgument q h) (num 12800*N) :=
    le_congr (by unfold chargeArgument; ipra_ring) (by dsimp only [N]; ipra_ring)
      (mul_le_mul_left (num 1600) (Common.mul_le_mul hqn hsquare))
  have n800 : Γ ⊢[PRAAx] le (num 800) N := by
    refine le_trans ?_ (sq_le_sq hn)
    exact le_of_eq_add (d := num 9200) (by ipra_ring)
  have pow4 (x : PTm n) : Γ ⊢[PRAAx] pw x (num 4) ≐ (x*x)*(x*x) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl x)).eqTrans ((pw_pow x two two).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl _) (Common.pw_two x)).eqTrans (Common.pw_two _)))
  have compare : Γ ⊢[PRAAx] le (num 12800*N) (pw (two*n₀) (num 4)) :=
    le_congr (by ipra_ring) ((by dsimp only [N]; ipra_ring : Γ ⊢[PRAAx] (num 16*N)*N ≐
      ((two*n₀)*(two*n₀))*((two*n₀)*(two*n₀))).eqTrans (pow4 (two*n₀)).eqSymm)
      (mul_le_mul_right N (mul_le_mul_left (num 16) n800))
  have positive : Γ ⊢[PRAAx] le (two*n₀) (unit T) :=
    le_trans (le_trans (Common.le_add_monus (two*n₀) one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have budget : Γ ⊢[PRAAx] le (chargeArgument q h) (unit (num 4*T)) :=
    le_trans small (le_trans compare (le_congr (.eqRefl _)
      ((pw_pow two T (num 4)).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl _))) (pw_le_pw (num 4) positive)))
  exact le_congr (.eqRefl _) (by ipra_ring) (rounded_charge_dyadic_bound q h (num 4*T) hq budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeDyadic
