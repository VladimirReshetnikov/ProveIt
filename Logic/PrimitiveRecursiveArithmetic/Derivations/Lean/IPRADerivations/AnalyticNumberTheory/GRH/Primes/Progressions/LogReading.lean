import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.AggregateReading

/-!
# GRH in iPRA, step 4: the compiled binary logarithm

The sentence `RiemannIPRA.GRH` compares binary logarithms `b(v) = ⌊log₂ v⌋` of the compiled
prime products. The packet computes them with

    logCode x = max_{i ≤ x} i · [2^i ≤ x]

(`PacketLanguage.logCode`, a `maxTo` aggregate). This module proves inside iPRA that, for every
term `x ≥ 1`, the compiled value `blog x` is the floor binary logarithm:

    2^{blog x} ≤ x < 2^{blog x + 1}          (`blog_spec`, `blog_le`, `lt_blog`).

The running maximum after `J` steps is the binary symbol `logAgg` (`readLog`, `logAgg_zero`,
`logAgg_succ`). The proof is one quantifier-free induction on `J ≥ 1` with the invariant

    2^M ≤ x,   M < J,   J ≤ M + 1  or  x < 2^{M+1},     M = logAgg(J, x).

At `J = x + 1`, the first alternative of the last clause would give `x ≤ M`, so `2^x ≤ x`,
which Bernoulli's inequality (`Core/Powers.pw_bernoulli_unit`) excludes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The compiled maximum as a binary symbol -/

/-- The body `i · [2^i ≤ x]` of `logCode`. -/
abbrev logBody : E ["i", "x"] := v "i" * leB (powE 2 (v "i")) (v "x")

/-- The running maximum of `logCode`: `logAgg(J, x) = max_{i < J} i · [2^i ≤ x]`. -/
abbrev logAgg : PR 2 :=
  .prec (aggInitR 1 .maximum) (aggStepR (program ["i", "x"] logBody) .maximum)

/-- The compiled binary logarithm. -/
abbrev blog (x : PTm k) : PTm k := ap1 logCode x

theorem aggAt_log (j x : PTm k) : aggAt .maximum logBody j ![x] = ap2 logAgg j x := by
  unfold ap2; rw [vec2_cases] <;> rfl

theorem readLog (x : PTm k) : Γ ⊢[PRAAx] blog x ≐ ap2 logAgg (succ x) x := by
  have hB : Reads (Γ := Γ) (ctx := ["x"]) (v "x" + 1) ![x] (x + num 1) :=
    readAdd (readVar _ _) (readNum _ _)
  have h : Γ ⊢[PRAAx] app logCode ![x] ≐ aggAt .maximum logBody (x + num 1) ![x] :=
    readAgg .maximum "i" logBody hB
  rw [aggAt_log] at h
  exact h.eqTrans (congrAp2 logAgg (succ_eq_add_one x).eqSymm (.eqRefl x))

theorem logAgg_zero (x : PTm k) : Γ ⊢[PRAAx] ap2 logAgg zero x ≐ zero := by
  have h := agg_zero_maximum (Γ := Γ) logBody ![x]
  rw [aggAt_log] at h
  exact h

theorem readLogBody (j x : PTm k) :
    Γ ⊢[PRAAx] bodyAt logBody j ![x] ≐ j * leBit (pw (num 2) j) x :=
  readMul (readVar _ _) (readLeB (readPow (readNum 2 _) (readVar _ _)) (readVar _ _))

theorem logAgg_succ (j x : PTm k) :
    Γ ⊢[PRAAx] ap2 logAgg (succ j) x ≐
      ap2 logAgg j x + monus (j * leBit (pw (num 2) j) x) (ap2 logAgg j x) := by
  have h := agg_max_succ (Γ := Γ) logBody j ![x]
  rw [aggAt_log, aggAt_log] at h
  exact h.eqTrans (congrAdd (.eqRefl _) (congrMonus (readLogBody j x) (.eqRefl _)))

/-! ## Two facts about powers of two -/

theorem le_one_two : Γ ⊢[PRAAx] le (succ zero) (num 2 : PTm k) :=
  Order.succ_le_succ (zero_le _)

/-- `x < 2^x` for `x = x' + 1`. -/
theorem lt_pw_two_self (x' : PTm k) : Γ ⊢[PRAAx] lt (succ x') (pw (num 2) (succ x')) := by
  have b := pw_bernoulli_unit (Γ := Γ) (succ zero) x'
  have e : Γ ⊢[PRAAx] pw (succ zero) (succ x') + succ x' * pw (succ zero) x' ≐ succ (succ x') := by
    refine (congrAdd (pw_base_one _) (congrMul (.eqRefl _) (pw_base_one _))).eqTrans ?_
    ipra_ring
  exact le_congr e (.eqRefl _) b

/-! ## The invariant -/

/-- Variables: `0 = j` with `J = j + 1`, and `1 = x'` with `x = x' + 1`. -/
abbrev logX : PTm 2 := succ (var 1)
abbrev logM : PTm 2 := ap2 logAgg (succ (var 0)) logX

/-- `2^M ≤ x`, `M < J`, and `J ≤ M + 1` or `x < 2^{M+1}`. -/
abbrev logInv : Fm PTm 2 :=
  le (pw (num 2) logM) logX ⋏
    (lt logM (succ (var 0)) ⋏
      (le (succ (var 0)) (succ logM) ⋎ lt logX (pw (num 2) (succ logM))))

private theorem logInv₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] logInv := by
  have h := agg_max_threshold (Γ := []) logBody ![logX] powF ![num 2] logX (var 0)
    (by
      rw [← vec2_cases]
      exact le_congr (pw_zero _).eqSymm (.eqRefl _) (Order.succ_le_succ (zero_le _)))
    ((readLogBody zero logX).eqTrans (zero_mul _))
    (by
      have hp : (fun i : Fin 1 => Syn.shift (![(num 2 : PTm 2)] i)) = ![num 2] := by
        funext i; fin_cases i; simp [Syn.shift, PTm.subst_num]
      have hw : (fun i : Fin 1 => Syn.shift (![logX] i)) = ![Syn.shift logX] := by
        funext i; fin_cases i; rfl
      have he := congrArg (bodyAt logBody (succ (var 0))) hw
      simpa only [List.map_nil, ← he, hp, ← vec2_cases, pw, ap2] using!
        readLogBody (Γ := []) (succ (var 0)) (Syn.shift logX))
  simpa only [maxThresholdSpec, ← vec2_cases, aggAt_log, logInv, logM, pw, ap2] using h

/-! ## The floor binary logarithm -/

/-- For `x = x' + 1`: `2^{blog x} ≤ x < 2^{blog x + 1}`. -/
theorem blog_spec (x' : PTm k) :
    Γ ⊢[PRAAx] le (pw (num 2) (blog (succ x'))) (succ x') ⋏
      lt (succ x') (pw (num 2) (succ (blog (succ x')))) := by
  have h := inst (Γ := Γ) logInv₀ ![succ x', x']
  simp only [logInv, logM, logX, pw, Fm.subst_and, Fm.subst_or, subst_le, subst_lt, subst_ap2,
    PTm.subst_num, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at h
  -- `M` is `logAgg (x + 1) x`, which is `blog x`.
  have e := (readLog (Γ := Γ) (succ x')).eqSymm
  have ha : Γ ⊢[PRAAx] le (pw (num 2) (ap2 logAgg (succ (succ x')) (succ x'))) (succ x') := .andE₁ h
  have hb : Γ ⊢[PRAAx] lt (ap2 logAgg (succ (succ x')) (succ x')) (succ (succ x')) := .andE₁ (.andE₂ h)
  have hc : Γ ⊢[PRAAx] le (succ (succ x')) (succ (ap2 logAgg (succ (succ x')) (succ x'))) ⋎
      lt (succ x') (pw (num 2) (succ (ap2 logAgg (succ (succ x')) (succ x')))) := .andE₂ (.andE₂ h)
  refine .andI (le_congr (congrAp2 powF e (.eqRefl _)) (.eqRefl _) ha) ?_
  refine .orE hc ?_ ?_
  · -- `x + 1 ≤ M + 1` gives `2^x ≤ 2^M ≤ x`, against `x < 2^x`.
    have hxM := Order.le_of_lt_succ (Prf.hyp0 :
      (le (succ (succ x')) (succ (ap2 logAgg (succ (succ x')) (succ x'))) :: Γ) ⊢[PRAAx]
        lt (succ x') (succ (ap2 logAgg (succ (succ x')) (succ x'))))
    exact le_lt_absurd _ (le_trans (pw_le_pw_exp le_one_two hxM) ha.wk) (lt_pw_two_self x')
  · exact lt_congr (.eqRefl _) (congrAp2 powF (congrSucc e.wk) (.eqRefl _)) Prf.hyp0

theorem blog_le (x' : PTm k) : Γ ⊢[PRAAx] le (pw (num 2) (blog (succ x'))) (succ x') :=
  .andE₁ (blog_spec x')

theorem lt_blog (x' : PTm k) : Γ ⊢[PRAAx] lt (succ x') (pw (num 2) (succ (blog (succ x')))) :=
  .andE₂ (blog_spec x')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
