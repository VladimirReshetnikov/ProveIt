import IPRADerivations.Combinatorics.KummerCarries
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.ClockMajorants

/-! The same prime-power cutoff used by the original GRH weight
construction bounds each binomial valuation by its digit width. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthBinomialValuation

open_ipra exports
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.Combinatorics.KummerCarries (cy cyB cy_at cy_le_one kummer_carries)
open LeanProofs.IPRA.Foundations.ClockMajorants (pw_mono_exp)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem carry_sum_le_width (p a b J : PTm k) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] le (ap2 (sumF cyB) J (pairT p (pairT a b))) J := by
  refine le_congr (.eqRefl _) (Common.mul_one_right J) (sum_le_uniform_bound cyB (.allI (.impI ?_)))
  let s : PTm (k+1) := var 0
  let sh (t : PTm k) := Syn.shift t
  let Δ := lt s (sh J) :: Γ.map Fm.shift
  have p' : Δ ⊢[PRAAx] sh p ≐ succ (pred (sh p)) := (Common.pos_shift hp).wk
  have read := cy_at (Γ := Δ) s (sh p) (sh a) (sh b)
  have bound := le_congr read.eqSymm (.eqRefl one) (cy_le_one p' (sh a) (sh b) (succ s))
  simpa only [s, sh, Δ, Syn.shift, subst_pairT, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using bound

private theorem carry_vanishes_above (p a b f j : PTm k)
    (hp : Γ ⊢[PRAAx] le one p)
    (small : Γ ⊢[PRAAx] lt (a+b) (pw p f)) (hj : Γ ⊢[PRAAx] le f j) :
    Γ ⊢[PRAAx] cy p a b j ≐ zero := by
  have pos := pw_pos' (Common.pos_of_one_le hp) j
  have total := lt_of_lt_of_le small (pw_mono_exp hp hj)
  have ha : Γ ⊢[PRAAx] lt a (pw p j) := lt_of_le_of_lt (le_add_right a b) total
  have hb : Γ ⊢[PRAAx] lt b (pw p j) := lt_of_le_of_lt (le_add_left b a) total
  have aa := (Division.div_mod_of_lt pos ha).andE₂
  have bb := (Division.div_mod_of_lt pos hb).andE₂
  exact (congrAp2 quoF (congrAdd aa bb) (.eqRefl (pw p j))).eqTrans (Division.div_mod_of_lt pos total).andE₁

/-- With `a+b < p^f`, at most `f` of the carries contributing
to the valuation of `choose (a+b) a` can be nonzero. -/
theorem val_binom_below_power (p a b f : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (small : Γ ⊢[PRAAx] lt (a+b) (pw p f)) :
    Γ ⊢[PRAAx] le (val p (binom (a+b) a)) f := by
  let n := a+b
  let x := pairT p (pairT a b)
  let len := monus n f
  let sum := fun i => ap2 (sumF cyB) i x
  refine le_congr (kummer_carries hp a b).eqSymm (.eqRefl f) ?_
  refine .orE (lt_or_le n f) ?_ ?_
  · exact le_trans (carry_sum_le_width p a b n (prime_eq_succ_pred hp).wk) (le_of_lt Prf.hyp0)
  · let Δ := le f n :: Γ
    have hf : Δ ⊢[PRAAx] le f n := Prf.hyp0
    have h₁ : Δ ⊢[PRAAx] le one p := le_trans (Order.succ_le_succ (zero_le one)) hp.andE₁.wk
    have tail : Δ ⊢[PRAAx] ap2 (sumF (offB cyB)) len (pairT f x) ≐ zero := by
      refine (sum_congr_bounded (offB cyB) (zero : PTm 2) (pairT f x) zero len (.allI (.impI ?_))).eqTrans
        (sum_zeroB len zero)
      let s : PTm (k+1) := var 0
      let sh (t : PTm k) := Syn.shift t
      let Θ := lt s (sh len) :: Δ.map Fm.shift
      have h₁' : Θ ⊢[PRAAx] le one (sh p) := (Order.shift_one_le h₁).wk
      have small' : Θ ⊢[PRAAx] lt (sh a+sh b) (pw (sh p) (sh f)) := by
        simpa only [sh, Syn.shift, PTm.subst_add, pw, subst_ap2] using (Order.shift_lt small.wk).wk
      have le : Θ ⊢[PRAAx] le (sh f) (succ (sh f+s)) :=
        le_trans (le_add_right _ _) (le_succ_self _)
      have read := (inst2_offB_pair (Γ := Θ) cyB s (sh f) (pairT (sh p) (pairT (sh a) (sh b)))).eqTrans
        (cy_at (sh f+s) (sh p) (sh a) (sh b))
      simpa only [Θ, s, sh, x, Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_zero, inst2] using
        read.eqTrans (carry_vanishes_above (sh p) (sh a) (sh b) (sh f) (succ (sh f+s)) h₁' small' le)
    have cut : Δ ⊢[PRAAx] sum n ≐ sum f :=
      (congrAp2 (sumF cyB) (eq_add_of_le hf) (.eqRefl x)).eqTrans
        ((sum_split cyB f len x).eqTrans ((congrAdd (.eqRefl (sum f)) tail).eqTrans (add_zero (sum f))))
    exact le_congr cut.eqSymm (.eqRefl f) (carry_sum_le_width p a b f (prime_eq_succ_pred hp).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthBinomialValuation
