import IPRADerivations.AnalyticNumberTheory.GRH.TrivialRange
import IPRADerivations.Core.Division

/-!
# GRH in iPRA, step 9: the packet's division is the library's division

The packet language divides by a bounded search,

    quotientR(a, b) = max_{i ≤ a} i · [i·b ≤ a]   (b ≥ 1),     quotientR(a, 0) = 0,

and builds `modE` and `digitE` on it; the polynomial words of the factor count (`residueWord`,
`monicAt`, `productEquals`, `divides`) all go through it. This module proves inside iPRA that, at
every positive divisor, the compiled quotient is the library's `quo` (`quotient_eq`), and that
`modE` is the library's `rem` (`mod_eq`). Then every statement of `Core/Division` applies to
the compiled terms. The proof is one quantifier-free induction on the running maximum, as for
the binary logarithm (`GRH/LogReading`), with `2^i` replaced by `i·b`. Uniqueness of the quotient
(`Division.le_quo_of_mul_le`, `Division.quo_lt_of_lt_mul`) identifies the two.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The compiled quotient as a ternary symbol -/

/-- The body `i · [i·b ≤ a]` of `quotientR`. -/
abbrev quoBody : E ["i", "a", "b"] := v "i" * leB (v "i" * v "b") (v "a")

/-- The running maximum of `quotientR`: `quoAgg(J, a, b) = max_{i < J} i · [i·b ≤ a]`. -/
abbrev quoAgg : PR 3 :=
  .prec (aggInitR 2 .maximum) (aggStepR (program ["i", "a", "b"] quoBody) .maximum)

theorem vec3_cases (a b c : PTm k) : (![a, b, c] : Fin 3 → PTm k) = Fin.cases a ![b, c] := by
  funext i; fin_cases i <;> rfl

theorem subst_vec3 {m : Nat} (σ : Fin k → PTm m) (f : PR 3) (a b c : PTm k) :
    Syn.subst σ (app f ![a, b, c]) = app f ![Syn.subst σ a, Syn.subst σ b, Syn.subst σ c] := by
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem aggAt_quo (j a b : PTm k) : aggAt .maximum quoBody j ![a, b] = app quoAgg ![j, a, b] := by
  rw [vec3_cases] <;> rfl

theorem quoAgg_zero (a b : PTm k) : Γ ⊢[PRAAx] app quoAgg ![zero, a, b] ≐ zero := by
  have h := agg_zero_maximum (Γ := Γ) quoBody ![a, b]
  rw [aggAt_quo] at h
  exact h

theorem readQuoBody (j a b : PTm k) :
    Γ ⊢[PRAAx] bodyAt quoBody j ![a, b] ≐ j * leBit (j * b) a :=
  readMul (readVar _ _) (readLeB (readMul (readVar _ _) (readVar _ _)) (readVar _ _))

theorem quoAgg_succ (j a b : PTm k) :
    Γ ⊢[PRAAx] app quoAgg ![succ j, a, b] ≐
      app quoAgg ![j, a, b] + monus (j * leBit (j * b) a) (app quoAgg ![j, a, b]) := by
  have h := agg_max_succ (Γ := Γ) quoBody j ![a, b]
  rw [aggAt_quo, aggAt_quo] at h
  exact h.eqTrans (congrAdd (.eqRefl _) (congrMonus (readQuoBody j a b) (.eqRefl _)))

theorem readQuotient (a b : PTm k) :
    Γ ⊢[PRAAx] ap2 quotientR a b ≐
      sg b * app quoAgg ![succ a, a, b] + monus (succ zero) b * num 0 := by
  have h : Γ ⊢[PRAAx] app quotientR ![a, b] ≐
      sg b * aggAt .maximum quoBody (a + num 1) ![a, b] + monus (succ zero) b * num 0 :=
    readIte (readVar _ _) (readAgg .maximum "i" quoBody (readAdd (readVar _ _) (readNum _ _)))
      (readNum 0 _)
  rw [aggAt_quo] at h
  refine h.eqTrans (congrAdd (congrMul (.eqRefl _) (congrApp quoAgg ?_)) (.eqRefl _))
  intro i
  fin_cases i
  · exact (succ_eq_add_one a).eqSymm
  · exact .eqRefl _
  · exact .eqRefl _

/-! ## The invariant -/

/-- Variables: `0 = j` with `J = j + 1`, `1 = a`, `2 = c` with divisor `B = c + 1`. -/
abbrev quoB : PTm 3 := succ (var 2)
abbrev quoQ : PTm 3 := app quoAgg ![succ (var 0), var 1, quoB]

/-- `Q·B ≤ a`, `Q < J`, and `J ≤ Q + 1` or `a < (Q + 1)·B`. -/
abbrev quoInv : Fm PTm 3 :=
  le (quoQ * quoB) (var 1) ⋏
    (lt quoQ (succ (var 0)) ⋏ (le (succ (var 0)) (succ quoQ) ⋎ lt (var 1) (succ quoQ * quoB)))

private theorem quoInv₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] quoInv := by
  ipra_ind (⟨le_QF _ _, lt_QF _ _, le_QF _ _, lt_QF _ _⟩) [quoQ, quoB, subst_le, subst_lt, subst_vec3]
  · -- `J = 1`: the running maximum is `0`.
    have hQ : ([] : List (Fm PTm 2)) ⊢[PRAAx] app quoAgg ![succ zero, var 0, succ (var 1)] ≐ zero := by
      refine (quoAgg_succ _ _ _).eqTrans ?_
      refine (congrAdd (quoAgg_zero _ _) (congrMonus (zero_mul _) (quoAgg_zero _ _))).eqTrans ?_
      exact (congrAdd (.eqRefl _) (zero_monus _)).eqTrans (zero_add _)
    refine .andI ?_ (.andI ?_ (.orI₁ ?_))
    · exact le_congr ((congrMul hQ (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _)
    · exact lt_congr hQ.eqSymm (.eqRefl _) (le_refl _)
    · exact le_congr (.eqRefl _) (congrSucc hQ).eqSymm (le_refl _)
  · have ha : [quoInv] ⊢[PRAAx] le (quoQ * quoB) (var 1) := .andE₁ Prf.hyp0
    have hb : [quoInv] ⊢[PRAAx] lt quoQ (succ (var 0)) := .andE₁ (.andE₂ Prf.hyp0)
    have hc : [quoInv] ⊢[PRAAx] le (succ (var 0)) (succ quoQ) ⋎ lt (var 1) (succ quoQ * quoB) :=
      .andE₂ (.andE₂ Prf.hyp0)
    have step := quoAgg_succ (Γ := [quoInv]) (succ (var 0)) (var 1) quoB
    refine .orE (lt_or_le (var 1) (succ (var 0) * quoB)) ?_ ?_
    · -- `a < J·B`: the body is `0` and the maximum stays.
      have hX : (lt (var 1) (succ (var 0) * quoB) :: [quoInv]) ⊢[PRAAx] lt (var 1) (succ (var 0) * quoB) :=
        Prf.hyp0
      have hM : (lt (var 1) (succ (var 0) * quoB) :: [quoInv]) ⊢[PRAAx]
          app quoAgg ![succ (succ (var 0)), var 1, quoB] ≐ quoQ := by
        refine step.wk.eqTrans ?_
        refine (congrAdd (.eqRefl _) (congrMonus ((congrMul (.eqRefl _) (leBit_of_lt hX)).eqTrans
          (mul_zero _)) (.eqRefl _))).eqTrans ?_
        exact (congrAdd (.eqRefl _) (zero_monus _)).eqTrans (add_zero _)
      refine .andI ?_ (.andI ?_ (.orI₂ ?_))
      · exact le_congr (congrMul hM (.eqRefl _)).eqSymm (.eqRefl _) ha.wk
      · exact lt_congr hM.eqSymm (.eqRefl _) (le_trans hb.wk (le_succ_self _))
      · refine .orE hc.wk ?_ ?_
        · have hJ : (le (succ (var 0)) (succ quoQ) :: lt (var 1) (succ (var 0) * quoB) :: [quoInv])
              ⊢[PRAAx] succ quoQ ≐ succ (var 0) := le_antisymm hb.wk.wk Prf.hyp0
          exact lt_congr (.eqRefl _)
            (congrMul (hJ.eqSymm.eqTrans (congrSucc hM.wk.eqSymm)) (.eqRefl _)) hX.wk
        · exact lt_congr (.eqRefl _) (congrMul (congrSucc hM.wk).eqSymm (.eqRefl _)) Prf.hyp0
    · -- `J·B ≤ a`: the body is `J` and the maximum becomes `J`.
      have hJx : (le (succ (var 0) * quoB) (var 1) :: [quoInv]) ⊢[PRAAx] le (succ (var 0) * quoB) (var 1) :=
        Prf.hyp0
      have hM : (le (succ (var 0) * quoB) (var 1) :: [quoInv]) ⊢[PRAAx]
          app quoAgg ![succ (succ (var 0)), var 1, quoB] ≐ succ (var 0) := by
        refine step.wk.eqTrans ?_
        refine (congrAdd (.eqRefl _) (congrMonus ((congrMul (.eqRefl _) (leBit_of_le hJx)).eqTrans
          ((mul_succ _ _).eqTrans ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _)))) (.eqRefl _))).eqTrans ?_
        exact (eq_add_of_le (le_of_lt hb.wk)).eqSymm
      refine .andI ?_ (.andI ?_ (.orI₁ ?_))
      · exact le_congr (congrMul hM (.eqRefl _)).eqSymm (.eqRefl _) hJx
      · exact lt_congr hM.eqSymm (.eqRefl _) (le_refl _)
      · exact le_congr (.eqRefl _) (congrSucc hM).eqSymm (le_refl _)

/-! ## The quotient and the remainder -/

/-- At a divisor `c + 1`: `Q·(c+1) ≤ a < (Q+1)·(c+1)` for `Q = quoAgg(a + 1, a, c + 1)`. -/
theorem quoAgg_spec (a c : PTm k) :
    Γ ⊢[PRAAx] le (app quoAgg ![succ a, a, succ c] * succ c) a ⋏
      lt a (succ (app quoAgg ![succ a, a, succ c]) * succ c) := by
  have h := inst (Γ := Γ) quoInv₀ ![a, a, c]
  simp only [quoInv, quoQ, quoB, Fm.subst_and, Fm.subst_or, subst_le, subst_lt, subst_vec3,
    ConciseIPRA.PTm.subst_succ, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have ha : Γ ⊢[PRAAx] le (app quoAgg ![succ a, a, succ c] * succ c) a := .andE₁ h
  have hc : Γ ⊢[PRAAx] le (succ a) (succ (app quoAgg ![succ a, a, succ c])) ⋎
      lt a (succ (app quoAgg ![succ a, a, succ c]) * succ c) := .andE₂ (.andE₂ h)
  refine .andI ha (.orE hc ?_ Prf.hyp0)
  -- `a < Q + 1 ≤ (Q + 1)·(c + 1)`.
  have hq : (le (succ a) (succ (app quoAgg ![succ a, a, succ c])) :: Γ) ⊢[PRAAx]
      le (succ (app quoAgg ![succ a, a, succ c])) (succ (app quoAgg ![succ a, a, succ c]) * succ c) := by
    ipra_le 𝔞 (succ (app quoAgg ![succ a, a, succ c])) * 𝔞 c
  exact lt_of_lt_of_le Prf.hyp0 hq

/-- The compiled quotient is the library's `quo` at every positive divisor. -/
theorem quotient_eq (a c : PTm k) : Γ ⊢[PRAAx] ap2 quotientR a (succ c) ≐ quo a (succ c) := by
  have sp := quoAgg_spec (Γ := Γ) a c
  have h1 : Γ ⊢[PRAAx] le (succ c * app quoAgg ![succ a, a, succ c]) a :=
    le_congr (mul_comm _ _) (.eqRefl _) (.andE₁ sp)
  have h2 : Γ ⊢[PRAAx] lt a (succ c * succ (app quoAgg ![succ a, a, succ c])) :=
    lt_congr (.eqRefl _) (mul_comm _ _) (.andE₂ sp)
  have hlo := Division.le_quo_of_mul_le (Γ := Γ) (.eqRefl (succ c)) h1
  have hhi := Order.le_of_lt_succ (Division.quo_lt_of_lt_mul (Γ := Γ) (.eqRefl (succ c)) h2)
  exact (readQuotient a (succ c)).eqTrans ((ite_of_succ (.eqRefl _)).eqTrans (le_antisymm hlo hhi))

/-- Division by zero gives zero. -/
theorem quotient_zero (a : PTm k) : Γ ⊢[PRAAx] ap2 quotientR a zero ≐ zero :=
  (readQuotient a zero).eqTrans (ite_of_zero (.eqRefl _))

/-- `a ∸ quo a B · B` is the library's remainder. -/
theorem mod_eq (a c : PTm k) :
    Γ ⊢[PRAAx] monus a (ap2 quotientR a (succ c) * succ c) ≐ rem a (succ c) := by
  have dm := Prf.andE₁ (div_mod_at (Γ := Γ) (x := a) (.eqRefl (succ c)))
  have e : Γ ⊢[PRAAx] a ≐ rem a (succ c) + ap2 quotientR a (succ c) * succ c :=
    dm.eqTrans ((add_comm _ _).eqTrans
      (congrAdd (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul (quotient_eq a c).eqSymm (.eqRefl _)))))
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus _ _)

/-! ## Readers for `divE` and `modE` -/

theorem readDivE {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (divE a b) w (ap2 quotientR x y) :=
  readCall2 quotientR ha hb

theorem readModE {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (modE a b) w (monus x (ap2 quotientR x y * y)) :=
  readSub ha (readMul (readDivE ha hb) hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
