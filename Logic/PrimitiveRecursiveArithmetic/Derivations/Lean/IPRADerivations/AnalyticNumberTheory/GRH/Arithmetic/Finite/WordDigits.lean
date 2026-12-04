import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.DivisorWitness
import IPRADerivations.Foundations.RuntimeWordAppend

/-!
# GRH in iPRA, step 16: words from digit bodies

Step (b) of the plan for `factorWordBound` builds polynomial arithmetic modulo `p` on base-`p`
words. Every operation is defined coefficientwise, as a packet sum

    word(c, J) = Σ_{j < J} c_j · p^j      (the body `c_j · p^j` is `wordBody dg ip`),

so no carry reasoning is ever needed. The one fact used about such sums is proved here
(`word_spec`, `word_lt`, `word_coef`): if every digit `c_j` is below `p`, then `word(c, J) < p^J` and
coefficient `i < J` of the word is `c_i`. The induction appends one digit at a time, with the
library's `Foundations/RuntimeWordAppend` (`append_bound`, `digit_new`, `digit_before`).

The base `p` is an outer variable of the program (`ip : Fin ctx.length`), so its reading does not
depend on the counter.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_bound digit_new digit_before)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-- The body `c_j · p^j`, for a digit body `dg` and the outer variable `ip` holding `p`. -/
def wordBody {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length) : E (name :: ctx) :=
  dg * powE (E.var (ctx := name :: ctx) ip.succ) (E.var (⟨0, Nat.succ_pos _⟩ : Fin (name :: ctx).length))

/-- `word(c, J) = Σ_{j < J} c_j · p^j`. -/
abbrev wordAt {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length) (J : PTm k)
    (w : Fin ctx.length → PTm k) : PTm k :=
  aggAt .total (wordBody dg ip) J w

theorem readWordBody {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length) (i : PTm k)
    (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] bodyAt (wordBody dg ip) i w ≐ bodyAt dg i w * pw (w ip) i :=
  readMul (.eqRefl _) (readPow (readVar _ _) (readVar _ _))

theorem coef_congr {p p' x x' j j' : PTm k} (hp : Γ ⊢[PRAAx] p ≐ p') (hx : Γ ⊢[PRAAx] x ≐ x')
    (hj : Γ ⊢[PRAAx] j ≐ j') : Γ ⊢[PRAAx] coef p x j ≐ coef p' x' j' :=
  congrAp2 remF (congrAp2 quoF hx (congrAp2 powF hj hp)) hp

/-- The digit word is below `p^J`, and its coefficients below `J` are the digits. -/
theorem word_spec {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) (J i : PTm k) (hP : Γ ⊢[PRAAx] le (succ zero) (w ip))
    (hdig : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (bodyAt dg (var 0) (fun l => Syn.shift (w l))) (Syn.shift (w ip))) :
    Γ ⊢[PRAAx] lt (wordAt dg ip J w) (pw (w ip) J) ⋏
      (lt i J ⟶ coef (w ip) (wordAt dg ip J w) i ≐ bodyAt dg i w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    lt (wordAt dg ip (var 0) ws) (pw (ws ip) (var 0)) ⋏
      (lt (Syn.shift i) (var 0) ⟶ coef (ws ip) (wordAt dg ip (var 0) ws) (Syn.shift i) ≐
        bodyAt dg (Syn.shift i) ws)
  have hPs : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (ws ip) := Order.shift_one_le hP
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, wordAt, aggAt, bodyAt, coef, rem, quo, pw, Fm.subst_and, Fm.subst_imp,
      Fm.subst_eq, subst_lt, subst_ap2, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    refine .andI ?_ (.impI (lt_zero_absurd _ Prf.hyp0))
    exact lt_congr (agg_zero_total (wordBody dg ip) w).eqSymm (pw_zero _).eqSymm (le_refl _)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, wordAt, aggAt, bodyAt, coef, rem, quo, pw, Fm.subst_and, Fm.subst_imp,
      Fm.subst_eq, subst_lt, subst_ap2, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hT : Δ ⊢[PRAAx] lt (wordAt dg ip (var 0) ws) (pw (ws ip) (var 0)) := .andE₁ ih
    have hv : Δ ⊢[PRAAx] lt (bodyAt dg (var 0) ws) (ws ip) :=
      hdig.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    have hm : Δ ⊢[PRAAx] le (succ zero) (ws ip) := hPs.wk.wk
    -- One more digit: `word(J' + 1) = append p J' word(J') c_{J'}`.
    have eT : Δ ⊢[PRAAx] wordAt dg ip (succ (var 0)) ws ≐
        append (ws ip) (var 0) (wordAt dg ip (var 0) ws) (bodyAt dg (var 0) ws) :=
      (agg_sum_succ (wordBody dg ip) (var 0) ws).eqTrans
        (congrAdd (.eqRefl _) (readWordBody dg ip (var 0) ws))
    refine .andI (lt_congr eT.eqSymm (.eqRefl _) (append_bound _ _ _ _ hT hv)) (.impI ?_)
    have hi : (lt (Syn.shift i) (succ (var 0)) :: Δ) ⊢[PRAAx] lt (Syn.shift i) (succ (var 0)) := Prf.hyp0
    refine (coef_congr (.eqRefl _) eT.wk (.eqRefl _)).eqTrans ?_
    refine .orE (Order.lt_succ_cases hi) ?_ ?_
    · -- An earlier digit is unchanged.
      have hlt : (lt (Syn.shift i) (var 0) :: lt (Syn.shift i) (succ (var 0)) :: Δ) ⊢[PRAAx]
          lt (Syn.shift i) (var 0) := Prf.hyp0
      exact (digit_before _ _ _ _ _ hm.wk.wk hlt).eqTrans (.impE (.andE₂ ih.wk.wk) hlt)
    · -- The new digit.
      have he : ((Syn.shift i ≐ var 0) :: lt (Syn.shift i) (succ (var 0)) :: Δ) ⊢[PRAAx]
          Syn.shift i ≐ var 0 := Prf.hyp0
      exact (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans
        ((digit_new _ _ _ _ hm.wk.wk hT.wk.wk hv.wk.wk).eqTrans (bodyAt_congr dg ws he).eqSymm)
  have h := qfIndAtMost (P := P) (le_refl J) ⟨trivial, trivial, trivial⟩ base step
  simp only [P, ws, wordAt, aggAt, bodyAt, coef, rem, quo, pw, Fm.subst_and, Fm.subst_imp,
    Fm.subst_eq, subst_lt, subst_ap2, subst_cases_app, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

theorem word_lt {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) (J : PTm k) (hP : Γ ⊢[PRAAx] le (succ zero) (w ip))
    (hdig : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (bodyAt dg (var 0) (fun l => Syn.shift (w l))) (Syn.shift (w ip))) :
    Γ ⊢[PRAAx] lt (wordAt dg ip J w) (pw (w ip) J) :=
  .andE₁ (word_spec dg ip w J zero hP hdig)

theorem word_coef {name : String} (dg : E (name :: ctx)) (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) {J i : PTm k} (hP : Γ ⊢[PRAAx] le (succ zero) (w ip))
    (hdig : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (bodyAt dg (var 0) (fun l => Syn.shift (w l))) (Syn.shift (w ip)))
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] coef (w ip) (wordAt dg ip J w) i ≐ bodyAt dg i w :=
  .impE (.andE₂ (word_spec dg ip w J i hP hdig)) hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
