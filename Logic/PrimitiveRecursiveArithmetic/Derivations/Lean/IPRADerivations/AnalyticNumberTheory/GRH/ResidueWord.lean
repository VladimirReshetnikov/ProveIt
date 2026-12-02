import IPRADerivations.AnalyticNumberTheory.GRH.DivisionReading
import IPRADerivations.AnalyticNumberTheory.GRH.WideRange

/-!
# GRH in iPRA, step 11: the coefficient word of `X^m − 1`

The factor count of obligation F2 runs over the base-`p` word `residueWord(m, H, u, v, p)` of the
lower coefficients of the monic polynomial of the sentence. At `(H, u, v) = (0, 0, 1)` that
polynomial is `X^m − 1`: its constant coefficient is `−1 ≡ p − 1` and the others vanish. This module
proves inside iPRA that `residueWord(m, 0, 0, 1, p) = p ∸ 1` for `m ≥ 1` and `p ≥ 2`
(`residue_eq`). It reads the packet's digit extraction through `GRH/DivisionReading`, so every step
is a statement of `Core/Division`.

With it, the remaining finite-field premise no longer mentions the coefficient word:
`factorWordBound` states `factorSum(p, j, m, p ∸ 1) ≤ m` for `p` passing the prime test,
`p ≥ 2`, `j ≥ 1`, `m ≥ 1`, and
`factor_of_word` derives `factorBound` from it (the case `m = 0` is an empty sum).
`grh_of_word_and_ratio_bounds_wide` restates the endpoint.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The packet's remainder -/

/-- `modE x y` as the packet computes it: `x ∸ quotientR(x, y)·y`. -/
abbrev pmod (x y : PTm k) : PTm k := monus x (ap2 quotientR x y * y)

theorem pmod_congr {x x' y y' : PTm k} (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] pmod x y ≐ pmod x' y' :=
  congrMonus hx (congrMul (congrAp2 quotientR hx hy) hy)

theorem pmod_of_zero {x y : PTm k} (hx : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] pmod x y ≐ zero :=
  (congrMonus hx (.eqRefl _)).eqTrans (zero_monus _)

theorem pquo_zero_left (b : PTm k) : Γ ⊢[PRAAx] ap2 quotientR zero b ≐ zero := by
  refine .orE (zero_or_succ b) ?_ ?_
  · exact (congrAp2 quotientR (.eqRefl _) Prf.hyp0).eqTrans (quotient_zero zero)
  · exact (congrAp2 quotientR (.eqRefl _) Prf.hyp0).eqTrans ((quotient_eq zero _).eqTrans (quo_zero _))

theorem pmod_of_lt {x y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] pmod x y ≐ x := by
  have hy' : Γ ⊢[PRAAx] y ≐ succ (pred y) := Common.pos_of_one_le hy
  exact (pmod_congr (.eqRefl x) hy').eqTrans ((mod_eq x (pred y)).eqTrans
    (Prf.andE₂ (Division.div_mod_of_lt (.eqRefl _) (lt_congr (.eqRefl _) hy' h))))

theorem pquo_of_lt {x y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] ap2 quotientR x y ≐ zero := by
  have hy' : Γ ⊢[PRAAx] y ≐ succ (pred y) := Common.pos_of_one_le hy
  exact (congrAp2 quotientR (.eqRefl _) hy').eqTrans ((quotient_eq x (pred y)).eqTrans
    (Prf.andE₁ (Division.div_mod_of_lt (.eqRefl _) (lt_congr (.eqRefl _) hy' h))))

theorem pmod_self {y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) : Γ ⊢[PRAAx] pmod y y ≐ zero := by
  have hy' : Γ ⊢[PRAAx] y ≐ succ (pred y) := Common.pos_of_one_le hy
  have e : Γ ⊢[PRAAx] succ (pred y) ≐ succ (pred y) * succ zero + zero := by ipra_ring
  exact (pmod_congr hy' hy').eqTrans ((mod_eq (succ (pred y)) (pred y)).eqTrans
    (Prf.andE₂ (div_mod_unique_at (.eqRefl _) e (zero_lt_succ _))))

theorem pquo_one_one : Γ ⊢[PRAAx] ap2 quotientR (succ zero : PTm k) (succ zero) ≐ succ zero := by
  have e : Γ ⊢[PRAAx] (succ zero : PTm k) ≐ succ zero * succ zero + zero := by ipra_ring
  exact (quotient_eq (succ zero) zero).eqTrans
    (Prf.andE₁ (div_mod_unique_at (.eqRefl _) e (zero_lt_succ _)))

/-- `digitE word base index` reads as `pmod(quotientR(word, base^index), base)`. -/
theorem readDigit {a b c : E ctx} {w} {x y z : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z) :
    Reads (Γ := Γ) (digitE a b c) w (pmod (ap2 quotientR x (pw y z)) y) :=
  readModE (readDivE ha (readPow hb hc)) hb

/-! ## The coefficients -/

/-- The body of `residueWord`: coefficient `i` times `p^i`. -/
abbrev resBody : E ["i", "d", "H", "u", "v", "p"] :=
  (modE (digitE (v "u") (v "H" + 2) (v "i") + v "p" - modE (digitE (v "v") (v "H" + 2) (v "i")) (v "p"))
    (v "p")) * powE (v "p") (v "i")

/-- The value of the body at index `i` and environment `e = (d, H, u, v, p)`. -/
abbrev resVal (e : Fin 5 → PTm k) (i : PTm k) : PTm k :=
  pmod (monus (pmod (ap2 quotientR (e 2) (pw (e 1 + num 2) i)) (e 1 + num 2) + e 4)
      (pmod (pmod (ap2 quotientR (e 3) (pw (e 1 + num 2) i)) (e 1 + num 2)) (e 4))) (e 4) *
    pw (e 4) i

theorem readResBody (i : PTm k) (e : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt resBody i e ≐ resVal e i :=
  readMul
    (readModE
      (readSub (readAdd (readDigit (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
          (readVar _ _))
        (readModE (readDigit (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
          (readVar _ _)))
      (readVar _ _))
    (readPow (readVar _ _) (readVar _ _))

theorem two_base : Γ ⊢[PRAAx] (zero + num 2 : PTm k) ≐ num 2 := zero_add _

/-- The constant coefficient: `(0 + p − 1) mod p = p − 1`. -/
theorem res_term_zero (e : Fin 5 → PTm k) (h1 : e 1 = zero) (h2 : e 2 = zero)
    (h3 : e 3 = succ zero) (hp : Γ ⊢[PRAAx] le (num 2) (e 4)) :
    Γ ⊢[PRAAx] resVal e zero ≐ monus (e 4) (succ zero) := by
  simp only [resVal, h1, h2, h3]
  have hB1 : Γ ⊢[PRAAx] le (succ zero) (zero + num 2) :=
    le_congr (.eqRefl _) two_base.eqSymm (Order.succ_le_succ (zero_le _))
  have h1B : Γ ⊢[PRAAx] lt (succ zero) (zero + num 2) :=
    le_congr (.eqRefl _) two_base.eqSymm (le_refl _)
  have hp1 : Γ ⊢[PRAAx] le (succ zero) (e 4) := le_trans le_one_two hp
  have du : Γ ⊢[PRAAx] pmod (ap2 quotientR zero (pw (zero + num 2) zero)) (zero + num 2) ≐ zero :=
    pmod_of_zero (pquo_zero_left _)
  have dvq : Γ ⊢[PRAAx] ap2 quotientR (succ zero) (pw (zero + num 2) zero) ≐ succ zero :=
    (congrAp2 quotientR (.eqRefl _) (pw_zero _)).eqTrans pquo_one_one
  have dvB : Γ ⊢[PRAAx] pmod (ap2 quotientR (succ zero) (pw (zero + num 2) zero)) (zero + num 2) ≐
      succ zero := (pmod_congr dvq (.eqRefl _)).eqTrans (pmod_of_lt hB1 h1B)
  have dvp := (pmod_congr dvB (.eqRefl (e 4))).eqTrans (pmod_of_lt hp1 hp)
  have inner := congrMonus ((congrAdd du (.eqRefl (e 4))).eqTrans (zero_add _)) dvp
  have mp : Γ ⊢[PRAAx] monus (e 4) (succ zero) ≐ pred (e 4) :=
    (monus_succ _ _).eqTrans (congrPred (monus_zero _))
  have hpp : Γ ⊢[PRAAx] e 4 ≐ succ (pred (e 4)) := Common.pos_of_one_le hp1
  have hlt : Γ ⊢[PRAAx] lt (monus (e 4) (succ zero)) (e 4) :=
    lt_congr mp.eqSymm (.eqRefl _) (le_congr (.eqRefl _) hpp.eqSymm (le_refl _))
  have c0 := (pmod_congr inner (.eqRefl (e 4))).eqTrans (pmod_of_lt hp1 hlt)
  exact (congrMul c0 (pw_zero _)).eqTrans
    ((mul_succ _ _).eqTrans ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _)))

/-- The higher coefficients: `(0 + p − 0) mod p = 0`. -/
theorem res_term_succ (e : Fin 5 → PTm k) (i : PTm k) (h1 : e 1 = zero) (h2 : e 2 = zero)
    (h3 : e 3 = succ zero) (hp : Γ ⊢[PRAAx] le (num 2) (e 4)) :
    Γ ⊢[PRAAx] resVal e (succ i) ≐ zero := by
  simp only [resVal, h1, h2, h3]
  have hB1 : Γ ⊢[PRAAx] le (succ zero) (zero + num 2) :=
    le_congr (.eqRefl _) two_base.eqSymm (Order.succ_le_succ (zero_le _))
  have hp1 : Γ ⊢[PRAAx] le (succ zero) (e 4) := le_trans le_one_two hp
  have hP2 : Γ ⊢[PRAAx] le (num 2) (pw (zero + num 2) (succ i)) :=
    le_congr ((one_mul _).eqTrans two_base) (pw_succ _ _).eqSymm
      (mul_le_mul_right (zero + num 2) (pw_one_le hB1 i))
  have hP1 : Γ ⊢[PRAAx] le (succ zero) (pw (zero + num 2) (succ i)) := le_trans le_one_two hP2
  have du : Γ ⊢[PRAAx] pmod (ap2 quotientR zero (pw (zero + num 2) (succ i))) (zero + num 2) ≐ zero :=
    pmod_of_zero (pquo_zero_left _)
  have dvq : Γ ⊢[PRAAx] ap2 quotientR (succ zero) (pw (zero + num 2) (succ i)) ≐ zero :=
    pquo_of_lt hP1 hP2
  have dvp : Γ ⊢[PRAAx]
      pmod (pmod (ap2 quotientR (succ zero) (pw (zero + num 2) (succ i))) (zero + num 2)) (e 4) ≐ zero :=
    pmod_of_zero (pmod_of_zero dvq)
  have inner := (congrMonus ((congrAdd du (.eqRefl (e 4))).eqTrans (zero_add _)) dvp).eqTrans
    (monus_zero _)
  have c := (pmod_congr inner (.eqRefl (e 4))).eqTrans (pmod_self hp1)
  exact (congrMul c (.eqRefl _)).eqTrans (zero_mul _)

/-! ## Sums whose terms vanish after the first -/

/-- If every term after the first vanishes, the running sum is constant from index `1` on. -/
theorem agg_sum_from_one {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k)
    (hf : (Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (succ (var 0)) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total body (succ N) w ≐ aggAt .total body (succ zero) w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) :=
    aggAt .total body (succ (var 0)) ws ≐ Syn.shift (aggAt .total body (succ zero) w)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact .eqRefl _
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .total body (succ (var 0)) ws ≐ Syn.shift (aggAt .total body (succ zero) w) := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt body (succ (var 0)) ws ≐ zero :=
      hf.weaken (List.subset_cons_of_subset _ (List.subset_cons_self _ _))
    exact (agg_sum_succ body (succ (var 0)) ws).eqTrans
      ((congrAdd (.eqRefl _) hb).eqTrans ((add_zero _).eqTrans ih))
  simpa only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using qfIndUpTo (P := P) N trivial base step

/-- A nonempty sum whose later terms vanish is its term at zero. -/
theorem agg_sum_first {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {J : PTm k}
    (hJ : Γ ⊢[PRAAx] le (succ zero) J)
    (hf : (Γ.map Fm.shift) ⊢[PRAAx] bodyAt body (succ (var 0)) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total body J w ≐ bodyAt body zero w := by
  refine (aggAt_bound_congr .total body w (Common.pos_of_one_le hJ)).eqTrans
    ((agg_sum_from_one body w (pred J) hf).eqTrans ((agg_sum_succ body zero w).eqTrans ?_))
  exact (congrAdd (agg_zero_total body w) (.eqRefl _)).eqTrans (zero_add _)

/-! ## The word of `X^m − 1` -/

/-- `residueWord(m, 0, 0, 1, p) = p ∸ 1` for `m ≥ 1` and `p ≥ 2`. -/
theorem residue_eq (m p : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m) (hp : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] residueTm m p ≐ monus p (succ zero) := by
  let e5 : Fin 5 → PTm k := five m zero zero (succ zero) p
  have r : Γ ⊢[PRAAx] residueTm m p ≐ aggAt .total resBody m e5 :=
    readAgg .total "i" resBody (readVar _ _)
  have hp' : (Γ.map Fm.shift) ⊢[PRAAx] le (num 2) (Syn.shift p) := by
    have h := Order.shift_le hp
    rw [show Syn.shift (num 2 : PTm k) = num 2 by simp [Syn.shift]] at h
    exact h
  have hf : (Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt resBody (succ (var 0)) (fun i => Syn.shift (e5 i)) ≐ zero :=
    (readResBody _ _).eqTrans (res_term_succ (fun i => Syn.shift (e5 i)) (var 0)
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift]) hp')
  exact r.eqTrans ((agg_sum_first resBody e5 hm hf).eqTrans
    ((readResBody zero e5).eqTrans (res_term_zero e5 rfl rfl rfl hp)))

/-! ## The factor count without the word -/

/-- The body of `factorSum`. -/
abbrev fsBody : E ["t", "p", "k", "d", "w"] :=
  eqB (modE (v "k") (v "t" + 1)) 0 * (v "t" + 1) *
    (sumTo "a" (powE (v "p") (v "t" + 1)) <|
      call PacketPolynomial.irred [v "p", v "t" + 1, v "a"] *
      call PacketPolynomial.divides [v "p", v "t" + 1, v "a", v "d", v "w"])

/-- At degree `0` the factor count is an empty sum. -/
theorem factor_zero_degree (p j w : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p j zero w) ≐ zero :=
  (readAgg (Γ := Γ) .total "t" fsBody (readVar _ _)).eqTrans (agg_zero_total fsBody _)

/-- For `p` passing the prime test, `p ≥ 2`, `j ≥ 1`, `m ≥ 1`: `factorSum(p, j, m, p ∸ 1) ≤ m`.
Variables: `2 = m`, `1 = p`, `0 = j`. -/
abbrev factorWordBound : Fm PTm 3 :=
  primeTest ⟶ (le (num 2) (var 1) ⟶ (le (succ zero) (var 0) ⟶ (le (succ zero) (var 2) ⟶
    le (app PacketPolynomial.factorSum (four (var 1) (var 0) (var 2) (monus (var 1) (succ zero)))) (var 2))))

/-- The factor count from its word form, in any context with the three hypotheses. -/
theorem factor_core {Δ : List (Fm PTm 3)} (hw : Δ ⊢[PRAAx] factorWordBound)
    (hpc : Δ ⊢[PRAAx] primeTest) (hp : Δ ⊢[PRAAx] le (num 2) (var 1))
    (hj : Δ ⊢[PRAAx] le (succ zero) (var 0)) :
    Δ ⊢[PRAAx] le (factorTm (var 2) (var 1) (var 0)) (var 2) := by
  refine .orE (zero_or_succ (var 2)) ?_ ?_
  · -- `m = 0`: an empty sum.
    have hm : ((var 2 ≐ zero : Fm PTm 3) :: Δ) ⊢[PRAAx] var 2 ≐ zero := Prf.hyp0
    have e : ((var 2 ≐ zero : Fm PTm 3) :: Δ) ⊢[PRAAx] factorTm (var 2) (var 1) (var 0) ≐ zero := by
      refine (congrApp PacketPolynomial.factorSum (us := four (var 1) (var 0) zero
        (residueTm (var 2) (var 1))) ?_).eqTrans (factor_zero_degree _ _ _)
      intro i; rcases casesFour i with h | h | h | h <;> subst i
      · exact .eqRefl _
      · exact .eqRefl _
      · exact hm
      · exact .eqRefl _
    exact le_congr e.eqSymm hm.eqSymm (le_refl _)
  · -- `m ≥ 1`: the word is `p ∸ 1`.
    have hm : ((var 2 ≐ succ (pred (var 2)) : Fm PTm 3) :: Δ) ⊢[PRAAx] var 2 ≐ succ (pred (var 2)) :=
      Prf.hyp0
    have hm1 : ((var 2 ≐ succ (pred (var 2)) : Fm PTm 3) :: Δ) ⊢[PRAAx] le (succ zero) (var 2) :=
      le_congr (.eqRefl _) hm.eqSymm (Order.succ_le_succ (zero_le _))
    have ew := residue_eq (var 2) (var 1) hm1 hp.wk
    have e : ((var 2 ≐ succ (pred (var 2)) : Fm PTm 3) :: Δ) ⊢[PRAAx]
        factorTm (var 2) (var 1) (var 0) ≐
          app PacketPolynomial.factorSum (four (var 1) (var 0) (var 2) (monus (var 1) (succ zero))) := by
      refine congrApp PacketPolynomial.factorSum ?_
      intro i; rcases casesFour i with h | h | h | h <;> subst i
      · exact .eqRefl _
      · exact .eqRefl _
      · exact .eqRefl _
      · exact ew
    exact le_congr e.eqSymm (.eqRefl _)
      (.impE (.impE (.impE (.impE hw.wk hpc.wk) hp.wk) hj.wk) hm1)

theorem factor_of_word (hw : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound :=
  .impI (.impI (.impI (factor_core hw.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))

/-- The closed judgment from the word form of the factor count and the two ratio bounds for
`n > K(m)²`. -/
theorem grh_of_word_and_ratio_bounds_wide (hw : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_factor_and_ratio_bounds_wide (factor_of_word hw) forward backward

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_word_and_ratio_bounds_wide
    (hw : ([] : List (Fm PTm 3)) ⊢[CPRAAx] factorWordBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_word_and_ratio_bounds_wide
    (qf_conservative ⟨le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _⟩ hw)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
