import IPRADerivations.Core.ClockedDescent
import ConciseIPRA.Lindenbaum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LogReading
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-!
# GRH in iPRA, step 5: bounds for compiled products and their binary logarithms

Elementary estimates used for the trivial range of the sentence and, later, for the floor
errors of the bit-logarithm:

* `agg_prod_le`: a compiled `prodTo` aggregate over `N` indices whose factors are at most `C`
  is at most `C^N`. The factor bound is a premise about the counter `var 0` below `N`, in the
  shifted context, which is what a nested aggregate supplies;
* `le_of_pw_two_le`, `le_of_pw_two_lt_succ`: the exponent comparisons behind `2^a ≤ 2^b`;
* `blog_zero`, `blog_le_of_le_pw` (`A ≤ 2^E` gives `b(A) ≤ E`), `blog_mono`.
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

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Substitution into a symbol applied to a counter and an environment -/

theorem subst_cases_app {L m : Nat} (σ : Fin k → PTm m) (P : PR (L + 1)) (j : PTm k)
    (w : Fin L → PTm k) :
    Syn.subst σ (app P (Fin.cases j w)) =
      app P (Fin.cases (Syn.subst σ j) (fun i => Syn.subst σ (w i))) :=
  subst_counter_app σ P j w

/-! ## Products of bounded factors -/

/-- Induction for a multiplicative aggregate, with accumulator first and counter second. -/
theorem agg_mul_ind (kind : Aggregate) {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k) (factor : PTm (k + 1))
    (zeroEq : Γ ⊢[PRAAx] aggAt kind body zero w ≐ succ zero)
    (stepEq : let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      Γ.map Fm.shift ⊢[PRAAx] aggAt kind body (succ (var 0)) ws ≐ aggAt kind body (var 0) ws * factor)
    (I : Fm PTm ((k + 1) + 1)) (hI : I.QF)
    (base : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst zero))).subst (Syn.inst (succ zero)))
    (step :
      let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      let a := aggAt kind body (var 0) ws
      (lt (var 0) (Syn.shift N) :: I.subst (Syn.inst a) :: Γ.map Fm.shift) ⊢[PRAAx]
        (I.subst (Syn.up (Syn.repl (succ (var 0))))).subst (Syn.inst (a * factor))) :
    Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt kind body N w)) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let a := aggAt kind body (var 0) ws
  let P := I.subst (Syn.inst a)
  suffices h : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h
  refine qfIndUpTo (P := P) N (ClockedDescent.subst_QF' hI _) ?_ ?_
  · simp only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact Prf.eqSubst1 _ zeroEq.eqSymm base
  · simp only [P, a, ws, Fm.subst_inst, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    exact .impI (Prf.eqSubst1 _ stepEq.wk.wk.eqSymm step)

/-- Induct on a compiled product with the accumulator in variable `0` and counter in variable `1`. -/
theorem agg_prod_ind {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k) (I : Fm PTm ((k + 1) + 1)) (hI : I.QF)
    (base : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst zero))).subst (Syn.inst (succ zero)))
    (step :
      let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
      let a := aggAt .product body (var 0) ws
      (lt (var 0) (Syn.shift N) :: I.subst (Syn.inst a) :: Γ.map Fm.shift) ⊢[PRAAx]
        (I.subst (Syn.up (Syn.repl (succ (var 0))))).subst (Syn.inst (a * bodyAt body (var 0) ws))) :
    Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt .product body N w)) :=
  agg_mul_ind .product body w N (bodyAt body (var 0) (fun i => Syn.shift (w i)))
    (agg_zero_product body w) (agg_prod_succ body (var 0) _) I hI base step

/-- A compiled product over `N` indices with every factor at most `C` is at most `C^N`. -/
theorem agg_prod_le {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N C : PTm k) (C' : PTm (k + 1)) (hC : Syn.shift C = C')
    (hf : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) C') :
    Γ ⊢[PRAAx] le (aggAt .product body N w) (pw C N) := by
  subst hC
  let I : Fm PTm ((k + 1) + 1) := le (var 0) (pw (Syn.shift (Syn.shift C)) (var 1))
  have h : Γ ⊢[PRAAx] (I.subst (Syn.up (Syn.inst N))).subst (Syn.inst (aggAt .product body N w)) := by
    refine agg_prod_ind body w N I (le_QF _ _) ?_ ?_
    · simpa [I, pw, Syn.subst_up_shift] using
        le_congr (.eqRefl _) (pw_zero (Γ := Γ) C).eqSymm (le_refl (succ zero))
    · simp only [I, subst_le, pw, subst_ap2, Syn.subst_var, Syn.up_zero, Syn.up_one,
        Syn.repl_zero, Syn.inst_zero, Syn.inst_one, Syn.subst_inst_shift, subst_repl_shift, Syn.subst_up_shift]
      exact le_congr (.eqRefl _) (pw_succ _ _).eqSymm
        (Common.mul_le_mul Prf.hyp1 (hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))))
  simpa [I, pw, Syn.subst_up_shift] using h

/-! ## Comparing powers of two -/

theorem pw_two_lt_succ (b : PTm k) : Γ ⊢[PRAAx] lt (pw (num 2) b) (pw (num 2) (succ b)) := by
  have hp := pw_one_le (Γ := Γ) le_one_two b
  have e := pw_succ (Γ := Γ) (num 2) b
  exact le_congr (.eqRefl _) e.eqSymm (by ipra_le sl hp)

/-- `2^b < 2^{a}` is impossible when `a ≤ b`; so `2^a ≤ 2^b` gives `a ≤ b`. -/
theorem le_of_pw_two_le {a b : PTm k} (h : Γ ⊢[PRAAx] le (pw (num 2) a) (pw (num 2) b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have hba : (lt b a :: Γ) ⊢[PRAAx] lt b a := Prf.hyp0
  exact le_lt_absurd _ (le_trans (pw_le_pw_exp le_one_two hba) h.wk) (pw_two_lt_succ b)

/-- `2^a < 2^{b+1}` gives `a ≤ b`. -/
theorem le_of_pw_two_lt_succ {a b : PTm k} (h : Γ ⊢[PRAAx] lt (pw (num 2) a) (pw (num 2) (succ b))) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have hba : (lt b a :: Γ) ⊢[PRAAx] lt b a := Prf.hyp0
  exact le_lt_absurd _ (pw_le_pw_exp le_one_two hba) h.wk

/-! ## The binary logarithm: zero, upper bounds, monotonicity -/

theorem blog_zero : Γ ⊢[PRAAx] blog (zero : PTm k) ≐ zero := by
  refine (readLog zero).eqTrans ((logAgg_succ zero zero).eqTrans ?_)
  refine (congrAdd (logAgg_zero _) (congrMonus (zero_mul _) (logAgg_zero _))).eqTrans ?_
  exact (congrAdd (.eqRefl _) (zero_monus _)).eqTrans (zero_add _)

/-- `A ≤ 2^E` gives `b(A) ≤ E`. -/
theorem blog_le_of_le_pw {A E : PTm k} (h : Γ ⊢[PRAAx] le A (pw (num 2) E)) :
    Γ ⊢[PRAAx] le (blog A) E := by
  refine .orE (zero_or_succ A) ?_ ?_
  · have hA : ((A ≐ zero) :: Γ) ⊢[PRAAx] A ≐ zero := Prf.hyp0
    exact le_congr ((congrAp1 logCode hA).eqTrans blog_zero).eqSymm (.eqRefl _) (zero_le E)
  · have hA : ((A ≐ succ (pred A)) :: Γ) ⊢[PRAAx] A ≐ succ (pred A) := Prf.hyp0
    have e : ((A ≐ succ (pred A)) :: Γ) ⊢[PRAAx] blog (succ (pred A)) ≐ blog A :=
      (congrAp1 logCode hA).eqSymm
    have h1 := le_congr (congrAp2 powF e (.eqRefl _)) hA.eqSymm (blog_le (pred A))
    exact le_of_pw_two_le (le_trans h1 h.wk)

/-- The compiled binary logarithm is nondecreasing. -/
theorem blog_mono {x y : PTm k} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] le (blog x) (blog y) := by
  refine .orE (zero_or_succ x) ?_ ?_
  · have hx : ((x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp0
    exact le_congr ((congrAp1 logCode hx).eqTrans blog_zero).eqSymm (.eqRefl _) (zero_le _)
  · have hx : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] x ≐ succ (pred x) := Prf.hyp0
    -- `y = (y ∸ 1) + 1` because `1 ≤ x ≤ y`.
    have hy1 : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] le (succ zero) y :=
      le_trans (le_congr (.eqRefl _) hx.eqSymm (Order.succ_le_succ (zero_le _))) h.wk
    have hy : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] y ≐ succ (pred y) :=
      Common.pos_of_one_le hy1
    have ex : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] blog (succ (pred x)) ≐ blog x :=
      (congrAp1 logCode hx).eqSymm
    have ey : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] blog (succ (pred y)) ≐ blog y :=
      (congrAp1 logCode hy).eqSymm
    have lo := le_congr (congrAp2 powF ex (.eqRefl _)) hx.eqSymm (blog_le (pred x))
    have hi := lt_congr hy.eqSymm (congrAp2 powF (congrSucc ey) (.eqRefl _)) (lt_blog (pred y))
    exact le_of_pw_two_lt_succ (lt_of_le_of_lt (le_trans lo h.wk) hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
