import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolution

/-! The original finite prime-power index implements the weighted Mangoldt divisor identity. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedMangoldtAgreement

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam Lw lamB DB inst2_lam inst2_DB ppI congrPpI lambda_divsum)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerMangoldt (lam_pw')
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open RetainedPrimePowerCoefficients
  (base exponent indicator indicator_support indicator_at_power subst_base subst_indicator)
open RetainedPrimePowerConvolution (divisorBit subst_divisorBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem inactive_weight (w : PTm 2) (d y : PTm n)
    (off : Γ ⊢[PRAAx] indicator d ≐ zero) :
    Γ ⊢[PRAAx] Lam w d y ≐ zero := by
  apply sum_zero_of_bounded
  refine .allI (.impI ?_)
  rw [show Syn.shift (pairT d y) = pairT (Syn.shift d) (Syn.shift y) by simp [Syn.shift], inst2_lam]
  let p : PTm (n+1) := var 0
  let d' := Syn.shift d
  let y' := Syn.shift y
  let Δ := lt p (Syn.shift (succ d)) :: Γ.map Fm.shift
  have no : Δ ⊢[PRAAx] indicator d' ≐ zero := by
    simpa only [Δ,d',Fm.shift,Syn.shift,Fm.subst_eq,subst_indicator,ConciseIPRA.PTm.subst_zero] using off.shift.wk
  have can : Δ ⊢[PRAAx] ppI p (fstT (pairT d' y')) ≐ ppI p d' := congrPpI (.eqRefl _) (fst_pair _ _)
  change Δ ⊢[PRAAx] isP p * ppI p (fstT (pairT d' y')) * inst2 w p (sndT (pairT d' y')) ≐ zero
  refine (congrMul (congrMul (.eqRefl _) can) (congrInst2 w (.eqRefl _) (snd_pair _ _))).eqTrans ?_
  refine .orE (isP_01 p) ?_ ?_
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left Prf.hyp0)
  · let Δ' := (isP p ≐ one) :: Δ
    have hp := prime_of_isP (Γ := Δ') Prf.hyp0
    have test : Δ' ⊢[PRAAx] ppI p d' ≐ zero := by
      refine .orE (zero_or_succ (val p d')) ?_ ?_
      · exact mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero)
      · let Δ'' := (val p d' ≐ succ (pred (val p d'))) :: Δ'
        have positive : Δ'' ⊢[PRAAx] le one (val p d') := Common.one_le_of_pos Prf.hyp0
        refine .orE (eq_or_ne (pw p (val p d')) d') ?_ ?_
        · have e : (pw p (val p d') ≐ d') :: Δ'' ⊢[PRAAx] indicator (pw p (val p d')) ≐ indicator d' := by
            ipra_congr (indicator (var 0) : PTm 1) with [Prf.hyp0] using [subst_indicator]
          exact one_ne_zero _ ((indicator_at_power p (val p d') hp.wk.wk positive.wk).eqSymm.eqTrans
            (e.eqTrans no.wk.wk.wk))
        · exact mul_eq_zero_of_right (eqb_of_ne Prf.hyp0)
    exact mul_eq_zero_of_left (mul_eq_zero_of_right test)

/-- The original retained index computes exactly `Λ_w` for any
natural prime weight body. -/
theorem weighted_mangoldt_at (w : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] Lam w d y ≐ indicator d*inst2 w (base d) y := by
  have cases : Γ ⊢[PRAAx] (indicator d ≐ zero) ⋎ (indicator d ≐ one) := by
    unfold indicator
    apply bit_cases
  refine .orE cases ?_ ?_
  · exact (inactive_weight w d y Prf.hyp0).eqTrans (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · let Δ := (indicator d ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] indicator d ≐ one := Prf.hyp0
    have support := indicator_support d on
    have align : Δ ⊢[PRAAx] Lam w d y ≐ Lam w (pw (base d) (exponent d)) y := by
      ipra_congr (Lam w (var 0) (var 1) : PTm 2)
        with [support.andE₂.andE₂.eqSymm,.eqRefl _]
        using [subst_ap2,subst_pairT,ConciseIPRA.PTm.subst_succ]
    exact align.eqTrans ((lam_pw' w support.andE₁ (Common.pos_of_one_le support.andE₂.andE₁) y).eqTrans
      ((congrMul on (.eqRefl _)).eqTrans (one_mul _)).eqSymm)

def weightedBody (w : PTm 2) : PTm 2 :=
  let d := var 0
  let x := var 1
  divisorBit (fstT x) d*(indicator d*inst2 w (base d) (sndT x))

theorem weighted_body_at (w : PTm 2) (m y d : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody w) d (pairT m y) ≐
      divisorBit m d*(indicator d*inst2 w (base d) y) := by
  change Γ ⊢[PRAAx] Syn.subst ![d,pairT m y]
    (divisorBit (fstT (var 1)) (var 0)*(indicator (var 0)*inst2 w (base (var 0)) (sndT (var 1)))) ≐ _
  simp only [LeanProofs.IPRA.PTm.subst_mul,subst_divisorBit,subst_indicator,subst_inst2,subst_base,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have bit : Γ ⊢[PRAAx] divisorBit (fstT (pairT m y)) d ≐ divisorBit m d := by
    ipra_congr (divisorBit (var 0) (var 1) : PTm 2) with [fst_pair m y,.eqRefl _]
  exact congrMul bit (congrMul (.eqRefl _) (congrInst2 w (.eqRefl _) (snd_pair m y)))

/-- The finite divisor sum over the retained index equals the original
weighted valuation sum, by the natural weighted Mangoldt identity. -/
theorem weighted_divisor_sum (w : PTm 2) (m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (sumF (weightedBody w)) (succ m) (pairT m y) ≐ Lw w m y := by
  have eq : Γ ⊢[PRAAx]
      ap2 (sumF (weightedBody w)) (succ m) (pairT m y) ≐ ap2 (sumF (DB w)) (succ m) (pairT m y) := by
    apply sum_congr_bounded
    refine .allI (.impI ?_)
    simp only [Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_succ]
    let sh (X : PTm n) := Syn.shift X
    let d : PTm (n+1) := var 0
    let Δ := lt d (succ (sh m)) :: Γ.map Fm.shift
    have read : Δ ⊢[PRAAx] inst2 (DB w) d (pairT (sh m) (sh y)) ≐
        divisorBit (sh m) d*Lam w d (sh y) := by
      rw [inst2_DB]
      refine congrMul ?_ ?_
      · exact congrMul (.eqRefl _) (Common.congrEqb (congrAp2 remF (fst_pair _ _) (.eqRefl _)) (.eqRefl _))
      · ipra_congr (Lam w (var 0) (var 1) : PTm 2)
          with [.eqRefl _,snd_pair _ _] using [subst_ap2,subst_pairT,ConciseIPRA.PTm.subst_succ]
    exact (weighted_body_at (Γ := Δ) w (sh m) (sh y) d).eqTrans
      ((congrMul (.eqRefl _) (weighted_mangoldt_at w d (sh y)).eqSymm).eqTrans read.eqSymm)
  exact eq.eqTrans (lambda_divsum w (Common.pos_of_one_le hm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedMangoldtAgreement
