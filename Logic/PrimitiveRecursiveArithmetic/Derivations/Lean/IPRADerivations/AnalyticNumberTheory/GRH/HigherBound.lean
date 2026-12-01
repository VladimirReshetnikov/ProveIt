import IPRADerivations.AnalyticNumberTheory.GRH.LayerSplit
import IPRADerivations.AnalyticNumberTheory.GRH.FactorBudget

/-!
# GRH in iPRA, step 50: the higher layers are small

The exponent bound `degreeBound` of `GRH/TrivialRange` is now closed (`degree_bound_closed`): it is
`GRH/DegreeReduction.degree_of_factor` applied to `GRH/ResidueWord.factor_of_word` applied to the
derived `GRH/FactorBudget.factor_word_bound`. So the trivial-range bounds hold without premise
(`primeProduct_le_closed`, `bits_le_closed`).

The higher layers of the compiled product (`GRH/LayerSplit.higherLayers`)

    H_m(x) = Π_{p ≤ x} [p prime] Π_{1 ≤ j < b(x)} [p^{j+1} ≤ x] p^{rootDegree(m, 0, 0, 1, p, j+1)}

are small (`higher_layers_le`): with `s = isqrt x`,

    H_m(x) ≤ ((x^m)^{b(x)})^{s+1}.

Only primes `p ≤ s` contribute. For `p ≥ s + 1` and `j ≥ 1`, `p^{j+1} ≥ p² ≥ (s + 1)² > x`
(`Core/Pairing.lt_isqrt_succ_sq`), so every higher factor of `p` is `1` (`inner_hi_le_one`,
`outer_hi_le_one`). For every `p`, each of the `b(x)` higher factors is at most `x^m` (exponent at most
`m` by `degree_bound_closed`, `inner_hi_le`, `outer_hi_le`). The packet product over `p < x + 1` is
then bounded by one induction that carries both `≤ C^N` and `≤ C^{s+1}` (`agg_prod_le_cut`).

The binary-logarithm form (`higher_bits_le`): `b(H_m(x)) ≤ (b(x)+1)·m·b(x)·(s+1)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The exponent bound, closed -/

/-- `degreeBound`, derived in the empty context. -/
theorem degree_bound_closed : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  degree_of_factor (factor_of_word factor_word_bound)

/-- `A_m(X) ≤ ((X^m)^{b(X)})^{X+1}`, without premise. -/
theorem primeProduct_le_closed (M X : PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le (app primeProduct (five M zero zero (succ zero) X))
      (pw (pw (pw X M) (blog X)) (X + num 1)) :=
  primeProduct_le degree_bound_closed M X hx

/-- `b(A_M(X)) ≤ (b(X)+1)·M·b(X)·(X+1)`, without premise. -/
theorem bits_le_closed (M X : PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le (bitsTm M X) (bitsBound M X) :=
  bits_le degree_bound_closed M X hx

/-! ## A shift and a cut product bound -/

theorem shift_lt_mul {a b c : PTm k} (h : Γ ⊢[PRAAx] lt a (b * c)) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift a) (Syn.shift b * Syn.shift c) := by
  have h' := Order.shift_lt h
  rw [show Syn.shift (b * c) = Syn.shift b * Syn.shift c by simp only [Syn.shift, PTm.subst_mul]] at h'
  exact h'

/-- A compiled product over `N` indices whose factors are at most `C ≥ 1`, and at most `1` from the
index `S` on, is at most `C^S`. -/
theorem agg_prod_le_cut {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N C S : PTm k) (C' : PTm (k + 1)) (hC : Syn.shift C = C')
    (hC1 : Γ ⊢[PRAAx] le (succ zero) C)
    (hlo : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) C')
    (hhi : (le (Syn.shift S) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) (succ zero)) :
    Γ ⊢[PRAAx] le (aggAt .product body N w) (pw C S) := by
  subst hC
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) :=
    le (aggAt .product body (var 0) ws) (pw (Syn.shift C) (var 0)) ⋏
      le (aggAt .product body (var 0) ws) (pw (Syn.shift C) (Syn.shift S))
  have hP : P.QF := ⟨le_QF _ _, le_QF _ _⟩
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, pw, Fm.subst_and, subst_le, subst_cases_app, subst_ap2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact .andI (le_congr (agg_zero_product body w).eqSymm (pw_zero C).eqSymm (le_refl _))
      (le_congr (agg_zero_product body w).eqSymm (.eqRefl _) (pw_one_le hC1 S))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, pw, Fm.subst_and, subst_le, subst_cases_app, subst_ap2, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have ih1 : Δ ⊢[PRAAx] le (aggAt .product body (var 0) ws) (pw (Syn.shift C) (var 0)) := Prf.andE₁ ih
    have ih2 : Δ ⊢[PRAAx] le (aggAt .product body (var 0) ws) (pw (Syn.shift C) (Syn.shift S)) :=
      Prf.andE₂ ih
    have hC1s : Δ ⊢[PRAAx] le (succ zero) (Syn.shift C) := (Order.shift_one_le hC1).wk.wk
    have hs : Δ ⊢[PRAAx] aggAt .product body (succ (var 0)) ws ≐
        aggAt .product body (var 0) ws * bodyAt body (var 0) ws :=
      agg_prod_succ body (var 0) ws
    refine .orE (lt_or_le (var 0) (Syn.shift S)) ?_ ?_
    · -- Below the cut: the factor is at most `C`.
      have hb : Δ ⊢[PRAAx] le (bodyAt body (var 0) ws) (Syn.shift C) :=
        hlo.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
      have hlt : (lt (var 0) (Syn.shift S) :: Δ) ⊢[PRAAx] lt (var 0) (Syn.shift S) := Prf.hyp0
      have h1 : (lt (var 0) (Syn.shift S) :: Δ) ⊢[PRAAx]
          le (aggAt .product body (succ (var 0)) ws) (pw (Syn.shift C) (succ (var 0))) :=
        le_congr hs.wk.eqSymm (pw_succ _ _).eqSymm (Common.mul_le_mul ih1.wk hb.wk)
      exact .andI h1 (le_trans h1 (pw_le_pw_exp hC1s.wk hlt))
    · -- From the cut on: the factor is at most `1`.
      have hb1 : (le (Syn.shift S) (var 0) :: Δ) ⊢[PRAAx] le (bodyAt body (var 0) ws) (succ zero) :=
        hhi.weaken (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_cons_self _ _)))
      have h1 : (le (Syn.shift S) (var 0) :: Δ) ⊢[PRAAx]
          le (aggAt .product body (succ (var 0)) ws) (pw (Syn.shift C) (succ (var 0))) :=
        le_congr hs.wk.eqSymm (pw_succ _ _).eqSymm
          (le_trans (Common.mul_le_mul ih1.wk hb1) (Common.mul_le_mul (le_refl _) hC1s.wk))
      have h2 : (le (Syn.shift S) (var 0) :: Δ) ⊢[PRAAx]
          le (aggAt .product body (succ (var 0)) ws) (pw (Syn.shift C) (Syn.shift S)) :=
        le_congr hs.wk.eqSymm (Common.mul_one_right _) (Common.mul_le_mul ih2.wk hb1)
      exact .andI h1 h2
  have h := qfIndAtMost (P := P) (le_refl N) hP base step
  simp only [P, ws, aggAt, pw, Fm.subst_and, subst_le, subst_cases_app, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact Prf.andE₂ h

/-! ## The higher factors are at most `x^m` -/

/-- Variables of `e = (p, m, 0, 0, 1, x)`: the higher factor at `j` is at most `x^m`. -/
theorem inner_hi_le (i : PTm k) (e : Fin 6 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (e 5))
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode (e 0)))
    (h2 : e 2 = zero) (h3 : e 3 = zero) (h4 : e 4 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt innerHi i e) (pw (e 5) (e 1)) :=
  le_congr (readInnerHi i e).eqSymm (.eqRefl _)
    (ite_le (inner_factor_le degree_bound_closed i e hx hpc h2 h3 h4) (pw_one_le hx (e 1)))

/-- The higher factor of every `p` is at most `(x^m)^{b(x)}`. -/
theorem outer_hi_le (p : PTm k) (w : Fin 5 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (w 4))
    (h1 : w 1 = zero) (h2 : w 2 = zero) (h3 : w 3 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt outerHi p w) (pw (pw (w 4) (w 0)) (blog (w 4))) := by
  have hC1 : Γ ⊢[PRAAx] le (succ zero) (pw (pw (w 4) (w 0)) (blog (w 4))) :=
    pw_one_le (pw_one_le hx (w 0)) (blog (w 4))
  refine le_congr (readOuterHi p w).eqSymm (.eqRefl _) ?_
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · -- `p` fails the prime test: the factor is `1`.
    exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) hC1.wk
  -- `p` passes the prime test: the factor is the product of the higher factors.
  let Δ : List (Fm PTm k) := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
  have hq : Δ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)) := Prf.hyp0
  have hpc : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
    le_congr (.eqRefl _) hq.eqSymm (Order.succ_le_succ (zero_le _))
  have hpcs : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
    simpa only [Syn.shift, subst_ap1] using Order.shift_one_le hpc
  have hf : (lt (var 0) (Syn.shift (blog (w 4))) :: Δ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt innerHi (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i)))
        (pw (Syn.shift (w 4)) (Syn.shift (w 0))) :=
    inner_hi_le (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i))
      (Order.shift_one_le (hx.wk (ψ := ap1 primeCode p ≐ succ (pred (ap1 primeCode p))))).wk hpcs.wk
      (by show Syn.shift (w 1) = zero; rw [h1]; simp [Syn.shift])
      (by show Syn.shift (w 2) = zero; rw [h2]; simp [Syn.shift])
      (by show Syn.shift (w 3) = succ zero; rw [h3]; simp [Syn.shift])
  have hin := agg_prod_le (Γ := Δ) innerHi (Fin.cases p w) (blog (w 4)) (pw (w 4) (w 0))
    (pw (Syn.shift (w 4)) (Syn.shift (w 0))) (by simp only [Syn.shift, pw, subst_ap2]) hf
  exact le_congr (ite_of_succ hq).eqSymm (.eqRefl _) hin

/-! ## Above the square root the higher factors are `1` -/

/-- Variables of `e = (p, m, 0, 0, 1, x)`: for `1 ≤ p` and `x < p²` the higher factor at `j` is at
most `1` (at `j = 0` it is masked; for `j ≥ 1`, `p^{j+1} ≥ p² > x`). -/
theorem inner_hi_le_one (i : PTm k) (e : Fin 6 → PTm k) (hp1 : Γ ⊢[PRAAx] le (succ zero) (e 0))
    (hpx : Γ ⊢[PRAAx] lt (e 5) (e 0 * e 0)) :
    Γ ⊢[PRAAx] le (bodyAt innerHi i e) (succ zero) := by
  refine le_congr (readInnerHi i e).eqSymm (.eqRefl _) ?_
  refine .orE (zero_or_succ i) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) (le_refl (succ zero))
  · have hi : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp0
    have hi1 : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] le (succ zero) i :=
      le_congr (.eqRefl _) hi.eqSymm (Order.succ_le_succ (zero_le _))
    have h2 : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] le (num 2) (i + num 1) := by
      ipra_le sl hi1
    have hlt : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] lt (e 5) (pw (e 0) (i + num 1)) :=
      lt_of_lt_of_le (lt_congr (.eqRefl _) (pw_two_eq (e 0)).eqSymm hpx.wk) (pw_le_pw_exp hp1.wk h2)
    have hin : ((i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] bodyAt innerBody i e ≐ num 1 :=
      (readInner i e).eqTrans (ite_of_zero (leBit_of_lt hlt))
    exact le_congr ((ite_of_succ hi).eqTrans hin).eqSymm (.eqRefl _) (le_refl (succ zero))

/-- For `1 ≤ p` and `x < p²` the higher factor of `p` is at most `1`. -/
theorem outer_hi_le_one (p : PTm k) (w : Fin 5 → PTm k) (hp1 : Γ ⊢[PRAAx] le (succ zero) p)
    (hpx : Γ ⊢[PRAAx] lt (w 4) (p * p)) :
    Γ ⊢[PRAAx] le (bodyAt outerHi p w) (succ zero) := by
  refine le_congr (readOuterHi p w).eqSymm (.eqRefl _) ?_
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) (le_refl (succ zero))
  let Δ : List (Fm PTm k) := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
  have hq : Δ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)) := Prf.hyp0
  have hp1s : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    Order.shift_one_le (hp1.wk (ψ := ap1 primeCode p ≐ succ (pred (ap1 primeCode p))))
  have hpxs : Δ.map Fm.shift ⊢[PRAAx] lt (Syn.shift (w 4)) (Syn.shift p * Syn.shift p) :=
    shift_lt_mul (hpx.wk (ψ := ap1 primeCode p ≐ succ (pred (ap1 primeCode p))))
  have hf : (lt (var 0) (Syn.shift (blog (w 4))) :: Δ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt innerHi (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i))) (succ zero) :=
    (inner_hi_le_one (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i)) hp1s hpxs).wk
  have hin := agg_prod_le (Γ := Δ) innerHi (Fin.cases p w) (blog (w 4)) (succ zero) (succ zero)
    (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift]) hf
  exact le_congr (ite_of_succ hq).eqSymm (.eqRefl _) (le_congr (.eqRefl _) (pw_base_one _) hin)

/-! ## The higher layers -/

/-- For `m ≥ 1` and `x ≥ 2`: `H_m(x) ≤ ((x^m)^{b(x)})^{isqrt(x)+1}`. (`m ≥ 1` is not used.) -/
theorem higher_layers_le (m x : PTm k) (_hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (higherLayers m x) (pw (pw (pw x m) (blog x)) (succ (isqrt x))) := by
  let w5 : Fin 5 → PTm k := five m zero zero (succ zero) x
  have hx1 : Γ ⊢[PRAAx] le (succ zero) x := le_trans le_one_two hx
  have hC1 : Γ ⊢[PRAAx] le (succ zero) (pw (pw x m) (blog x)) := pw_one_le (pw_one_le hx1 m) (blog x)
  -- `x < (isqrt x + 1)²`.
  have e : Γ ⊢[PRAAx] isqrt x + succ zero ≐ succ (isqrt x) := (succ_eq_add_one (isqrt x)).eqSymm
  have hsq : Γ ⊢[PRAAx] lt x (succ (isqrt x) * succ (isqrt x)) :=
    lt_congr (.eqRefl _) (congrMul e e) (lt_isqrt_succ_sq x)
  have hsqs : Γ.map Fm.shift ⊢[PRAAx]
      lt (Syn.shift x) (Syn.shift (succ (isqrt x)) * Syn.shift (succ (isqrt x))) :=
    shift_lt_mul hsq
  have hS1s : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (succ (isqrt x))) :=
    Order.shift_one_le (Order.succ_le_succ (zero_le _))
  have hlo : (lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt outerHi (var 0) (fun i => Syn.shift (w5 i)))
        (pw (pw (Syn.shift x) (Syn.shift m)) (blog (Syn.shift x))) :=
    outer_hi_le (var 0) (fun i => Syn.shift (w5 i)) (Order.shift_one_le hx1).wk
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift])
  have hhi : (le (Syn.shift (succ (isqrt x))) (var 0) :: lt (var 0) (Syn.shift (succ x)) ::
      Γ.map Fm.shift) ⊢[PRAAx] le (bodyAt outerHi (var 0) (fun i => Syn.shift (w5 i))) (succ zero) := by
    have hpS : (le (Syn.shift (succ (isqrt x))) (var 0) :: lt (var 0) (Syn.shift (succ x)) ::
        Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift (succ (isqrt x))) (var 0) := Prf.hyp0
    exact outer_hi_le_one (var 0) (fun i => Syn.shift (w5 i)) (le_trans hS1s.wk.wk hpS)
      (lt_of_lt_of_le hsqs.wk.wk (Common.mul_le_mul hpS hpS))
  exact agg_prod_le_cut outerHi w5 (succ x) (pw (pw x m) (blog x)) (succ (isqrt x))
    (pw (pw (Syn.shift x) (Syn.shift m)) (blog (Syn.shift x)))
    (by simp only [Syn.shift, pw, blog, subst_ap2, subst_ap1]) hC1 hlo hhi

/-- For `m ≥ 1` and `x ≥ 2`: `b(H_m(x)) ≤ (b(x)+1)·m·b(x)·(isqrt(x)+1)`. -/
theorem higher_bits_le (m x : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (blog (higherLayers m x)) (succ (blog x) * m * blog x * succ (isqrt x)) := by
  have hH := higher_layers_le m x hm hx
  have hXb := le_pw_blog (le_trans le_one_two hx)
  have h1 : Γ ⊢[PRAAx] le (pw x m) (pw (num 2) (succ (blog x) * m)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw m hXb)
  have h2 : Γ ⊢[PRAAx] le (pw (pw x m) (blog x)) (pw (num 2) (succ (blog x) * m * blog x)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ h1)
  have h3 : Γ ⊢[PRAAx] le (pw (pw (pw x m) (blog x)) (succ (isqrt x)))
      (pw (num 2) (succ (blog x) * m * blog x * succ (isqrt x))) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ h2)
  exact blog_le_of_le_pw (le_trans hH h3)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
