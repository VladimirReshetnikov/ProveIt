import IPRADerivations.AnalyticNumberTheory.GRH.ProductTest

/-!
# GRH in iPRA, step 15: witnesses for `anyTo`, and the quotient of a divisor

`GRH/BoundedTests.any_intro` turns one positive body into `anyTo = 1`. The converse needs a witness,
and iPRA has no unbounded choice: the witness is a term. For any compiled body, the running maximum

    witAt body J w = max_{i < J} i · sg(body(i)),

a `maxTo` aggregate over the body `i · clip(body)` (`witBody`), is such a term:

* `any_elim`: if `anyTo_{i < J} body(i) ≥ 1`, then `witAt body J w < J` and `body(witAt body J w) ≥ 1`.

The proof is one bounded induction with the invariant `M ≤ J` and
`anyTo ≥ 1 → M < J ∧ body(M) ≥ 1`. For divisibility it gives the quotient word (`div_elim`):
`divides(p, e, a, d, w) = 1` yields `e ≤ d`, a word `q < p^{d−e}` and `productEquals(p, e, a, d − e, q, w) = 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The witness -/

/-- The body `i · clip(body(i))` of the witness. -/
def witBody {name : String} (body : E (name :: ctx)) : E (name :: ctx) :=
  E.var (⟨0, Nat.succ_pos _⟩ : Fin (name :: ctx).length) * call clipR [body]

/-- The witness `max_{i < J} i · sg(body(i))`. -/
abbrev witAt {name : String} (body : E (name :: ctx)) (J : PTm k) (w : Fin ctx.length → PTm k) : PTm k :=
  aggAt .maximum (witBody body) J w

theorem readWit {name : String} (body : E (name :: ctx)) (i : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] bodyAt (witBody body) i w ≐ i * sg (bodyAt body i w) :=
  readMul (readVar _ _) ((readCall1 clipR (.eqRefl _)).eqTrans (clip_eq_sg _))

/-! ## `anyTo` elimination -/

/-- If the existential test is positive, the witness lies below the bound and passes the test. -/
theorem any_elim {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J : PTm k}
    (hany : Γ ⊢[PRAAx] le (succ zero) (aggAt .someBit body J w)) :
    Γ ⊢[PRAAx] lt (witAt body J w) J ⋏ le (succ zero) (bodyAt body (witAt body J w) w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    le (witAt body (var 0) ws) (var 0) ⋏
      (le (succ zero) (aggAt .someBit body (var 0) ws) ⟶
        (lt (witAt body (var 0) ws) (var 0) ⋏ le (succ zero) (bodyAt body (witAt body (var 0) ws) ws)))
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, witAt, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt,
      subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    refine .andI (le_congr (agg_zero_maximum (witBody body) w).eqSymm (.eqRefl _) (le_refl _)) ?_
    refine .impI ?_
    exact lt_irrefl zero _ (le_congr (.eqRefl _) (agg_zero_someBit body w) Prf.hyp0)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, witAt, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt,
      subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hM : Δ ⊢[PRAAx] le (witAt body (var 0) ws) (var 0) := .andE₁ ih
    have recM := agg_max_succ (Γ := Δ) (witBody body) (var 0) ws
    have recS := agg_any_succ (Γ := Δ) body (var 0) ws
    have rw0 := readWit (Γ := Δ) body (var 0) ws
    refine .orE (zero_or_succ (bodyAt body (var 0) ws)) ?_ ?_
    · -- The new body is `0`: the witness and the test stay.
      let Δ0 := (bodyAt body (var 0) ws ≐ zero) :: Δ
      have hb : Δ0 ⊢[PRAAx] bodyAt body (var 0) ws ≐ zero := Prf.hyp0
      have hsg : Δ0 ⊢[PRAAx] sg (bodyAt body (var 0) ws) ≐ zero :=
        (Common.congrSg hb).eqTrans sg_zero
      have eM : Δ0 ⊢[PRAAx] witAt body (succ (var 0)) ws ≐ witAt body (var 0) ws := by
        refine recM.wk.eqTrans ?_
        refine (congrAdd (.eqRefl _) (congrMonus (rw0.wk.eqTrans
          (mul_eq_zero_of_right hsg)) (.eqRefl _))).eqTrans ?_
        exact (congrAdd (.eqRefl _) (zero_monus _)).eqTrans (add_zero _)
      have eS : Δ0 ⊢[PRAAx] aggAt .someBit body (succ (var 0)) ws ≐ sg (aggAt .someBit body (var 0) ws) :=
        recS.wk.eqTrans (Common.congrSg (add_eq_of_right_zero hb))
      refine .andI (le_congr eM.eqSymm (.eqRefl _) (le_trans hM.wk (le_succ_self _))) (.impI ?_)
      have hS : (le (succ zero) (aggAt .someBit body (succ (var 0)) ws) :: Δ0) ⊢[PRAAx]
          le (succ zero) (aggAt .someBit body (var 0) ws) :=
        pos_of_sg (le_congr (.eqRefl _) eS.wk Prf.hyp0)
      have h2 := Prf.impE (Prf.andE₂ ih.wk.wk) hS
      refine .andI ?_ ?_
      · exact lt_congr eM.wk.eqSymm (.eqRefl _) (le_trans (Prf.andE₁ h2) (le_succ_self _))
      · exact le_congr (.eqRefl _) (bodyAt_congr body ws eM.wk).eqSymm (Prf.andE₂ h2)
    · -- The new body is positive: the witness becomes `J'`.
      let Δ1 := (bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws))) :: Δ
      have hb : Δ1 ⊢[PRAAx] bodyAt body (var 0) ws ≐ succ (pred (bodyAt body (var 0) ws)) := Prf.hyp0
      have hsg : Δ1 ⊢[PRAAx] sg (bodyAt body (var 0) ws) ≐ succ zero :=
        (Common.congrSg hb).eqTrans (sg_succ _)
      have eM : Δ1 ⊢[PRAAx] witAt body (succ (var 0)) ws ≐ var 0 := by
        refine recM.wk.eqTrans ?_
        refine (congrAdd (.eqRefl _) (congrMonus (rw0.wk.eqTrans ((congrMul (.eqRefl _) hsg).eqTrans (Common.mul_one_right _)))
          (.eqRefl _))).eqTrans ?_
        exact (eq_add_of_le hM.wk).eqSymm
      refine .andI (le_congr eM.eqSymm (.eqRefl _) (le_succ_self _)) (.impI (.andI ?_ ?_))
      · exact lt_congr eM.wk.eqSymm (.eqRefl _) (le_refl _)
      · exact le_congr (.eqRefl _) (bodyAt_congr body ws eM.wk).eqSymm
          (Common.one_le_of_pos hb.wk)
  have h := qfIndAtMost (P := P) (le_refl J) ⟨trivial, trivial, trivial, trivial⟩ base step
  simp only [P, ws, witAt, aggAt, bodyAt, Fm.subst_and, Fm.subst_imp, subst_le, subst_lt,
    subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact .impE (Prf.andE₂ h) hany

/-! ## The quotient of a divisor -/

/-- The quotient word found by `divides`. -/
abbrev quotWord (e5 : Fin 5 → PTm k) : PTm k :=
  witAt divBody (pw (e5 0) (monus (e5 3) (e5 1))) e5

/-- `divides = 1` gives `e ≤ d`, the quotient word below `p^{d−e}` and the product test. -/
theorem div_elim (e5 : Fin 5 → PTm k)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides e5 ≐ succ zero) :
    Γ ⊢[PRAAx] le (e5 1) (e5 3) ⋏
      (lt (quotWord e5) (pw (e5 0) (monus (e5 3) (e5 1))) ⋏
        le (succ zero) (app PacketPolynomial.productEquals
          (six (e5 0) (e5 1) (e5 2) (monus (e5 3) (e5 1)) (quotWord e5) (e5 4)))) := by
  have factors := mul_pos_elim (one_le_of_eq_one ((readDivides (Γ := Γ) e5).eqSymm.eqTrans hdiv))
  have hw := any_elim divBody e5 factors.andE₂
  exact .andI (le_of_leBit_pos factors.andE₁) (.andI hw.andE₁
    (le_congr (.eqRefl _) (readDivBody _ e5) hw.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
