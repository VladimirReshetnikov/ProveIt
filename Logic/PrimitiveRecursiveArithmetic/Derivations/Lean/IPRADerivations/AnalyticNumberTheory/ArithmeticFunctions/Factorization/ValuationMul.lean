import IPRADerivations.Combinatorics.LegendreDigits
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree

/-!
# Uniqueness and additivity of the `p`-adic valuation

Reusable infrastructure for `lem:legendre` and `thm:valuation` of
`catalan_numbers_ipra_2026-11-16` and for the factorization packets. For `p ≥ 2` and `m ≥ 1`, the
valuation `v_p(m) = val p m` of `AnalyticNumberTheory/ArithmeticFunctions/Factorization/Valuation` satisfies:

* `val_unique`: if `m = p^e c` with `p ∤ c`, then `v_p(m) = e`;
* `val_one`: `v_p(1) = 0`;
* `val_mul` (for a prime `p`): `v_p(a b) = v_p(a) + v_p(b)` for `a, b ≥ 1`, using Euclid's lemma on
  the cofactors;
* `val_fact_succ`: `v_p((m + 1)!) = v_p(m!) + v_p(m + 1)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_val_pos)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel binom_eq)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (pos_mul')
open LeanProofs.IPRA.Probability.SortingBound (fct fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialThree (pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias p_pos := Common.pos_of_two_le

/-! ## Uniqueness -/

private theorem power_factor {p s t : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] pw p t * c ≐ pw p s * (pw p (monus t s) * c) :=
  (congrMul ((congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans (pw_add _ _ _)) (.eqRefl c)).eqTrans
    (mul_assoc _ _ _)

section Unique

variable {p m e c : PTm n}

/-- `e < v_p(m)` is impossible: it would make `p ∣ c`. -/
theorem not_lt_val (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] m ≐ pw p e * c) (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hlt : Γ ⊢[PRAAx] lt e (val p m)) : Γ ⊢[PRAAx] le (val p m) e := by
  let c' := quo m (pw p (val p m))
  let r := pw p (monus (val p m) (succ e)) * c'
  have eq : Γ ⊢[PRAAx] pw p e * c ≐ pw p e * (p * r) :=
    h.eqSymm.eqTrans ((cof_eq hp).eqTrans ((power_factor c' hlt).eqTrans
      ((congrMul (pw_succ p e) (.eqRefl r)).eqTrans (mul_assoc _ _ _))))
  have hd := dvd_of_eq' (p_pos hp) (mul_cancel (pw_pos' (p_pos hp) e) eq)
  exact .botE _ (.impE hc hd)

/-- `v_p(m) < e` is impossible: it would make `p^{v+1} ∣ m`. -/
theorem not_val_lt (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] m ≐ pw p e * c)
    (hlt : Γ ⊢[PRAAx] lt (val p m) e) : Γ ⊢[PRAAx] le e (val p m) := by
  have hd := dvd_of_eq' (pw_pos' (p_pos hp) (succ (val p m))) (h.eqTrans (power_factor c hlt))
  exact .botE _ (.impE (val_not_dvd hp hm) hd)

/-- `m = p^e c` with `p ∤ c` gives `v_p(m) = e`. -/
theorem val_unique (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] m ≐ pw p e * c)
    (hc : Γ ⊢[PRAAx] neg (dvd p c)) : Γ ⊢[PRAAx] val p m ≐ e :=
  le_antisymm (.orE (lt_or_le e (val p m)) (not_lt_val hp.wk h.wk hc.wk Prf.hyp0) Prf.hyp0)
    (.orE (lt_or_le (val p m) e) (not_val_lt hp.wk hm.wk h.wk Prf.hyp0) Prf.hyp0)

end Unique

theorem not_dvd_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] neg (dvd p one) := by
  refine .impI ?_
  have l := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le' (p_pos hp.wk) Prf.hyp0 (pos_of_eq_succ (c := zero) (.eqRefl _))
  exact lt_irrefl one _ (le_trans hp.wk l)

/-- An input not divisible by the valuation base has valuation zero. -/
theorem val_zero_of_not_dvd {p m : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] neg (dvd p m)) :
    Γ ⊢[PRAAx] val p m ≐ zero :=
  val_unique hp hm (c := m) ((one_mul _).eqSymm.eqTrans (congrMul (pw_zero _).eqSymm (.eqRefl _))) h

/-- `v_p(1) = 0`. -/
theorem val_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] val p one ≐ zero :=
  val_zero_of_not_dvd hp Common.one_pos (not_dvd_one hp)

theorem val_congr (p : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m') : Γ ⊢[PRAAx] val p m ≐ val p m' :=
  congrAp2 _ (congrSucc h) (LeanProofs.IPRA.congrPairT (.eqRefl p) h)

/-! ## Additivity -/

/-- `v_p(a b) = v_p(a) + v_p(b)` for a prime `p` and `a, b ≥ 1`. -/
theorem val_mul {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) : Γ ⊢[PRAAx] val p (a * b) ≐ val p a + val p b := by
  have h2 : Γ ⊢[PRAAx] le two p := Prf.andE₁ hp
  have ca := cof_eq (m := a) h2; have cb := cof_eq (m := b) h2
  refine val_unique h2 (pos_mul' ha hb) (c := quo a (pw p (val p a)) * quo b (pw p (val p b))) ?_ ?_
  · refine (congrMul ca cb).eqTrans (.eqTrans ?_ (congrMul (pw_add _ _ _).eqSymm (.eqRefl _)))
    ipra_ring
  · refine .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) ?_ ?_)
    · exact .impE (cof_not_dvd h2.wk.wk ha.wk.wk) Prf.hyp0
    · exact .impE (cof_not_dvd h2.wk.wk hb.wk.wk) Prf.hyp0

/-- An in-range binomial coefficient is positive. -/
theorem binom_pos {N K : PTm n} (h : Γ ⊢[PRAAx] le K N) :
    Γ ⊢[PRAAx] binom N K ≐ succ (pred (binom N K)) :=
  pos_of_eq_mul (Primes.fact_pos N) (binom_eq h)

/-- Read the valuation of a factorization of a factorial with two factorial factors. -/
theorem val_fact_factor {p N K L c : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] fact N ≐ (fact K * fact L) * c) :
    Γ ⊢[PRAAx] val p (fact N) ≐ (val p (fact K) + val p (fact L)) + val p c := by
  have hK := Primes.fact_pos (Γ := Γ) K
  have hL := Primes.fact_pos (Γ := Γ) L
  have hc := pos_of_eq_mul (Primes.fact_pos N) h
  exact (val_congr p h).eqTrans ((val_mul hp (pos_mul' hK hL) hc).eqTrans
    (congrAdd (val_mul hp hK hL) (.eqRefl _)))

/-- The factorial valuation splits into the two lower factorials and the binomial coefficient. -/
theorem val_binom_factorials {p N K : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le K N) :
    Γ ⊢[PRAAx] val p (fact N) ≐
      (val p (fact K) + val p (fact (monus N K))) + val p (binom N K) :=
  val_fact_factor hp (binom_eq h)

/-- `v_p((m + 1)!) = v_p(m!) + v_p(m + 1)`. -/
theorem val_fact_succ {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (m : PTm n) :
    Γ ⊢[PRAAx] val p (fct (succ m)) ≐ val p (fct m) + val p (succ m) :=
  (val_congr p (fact_succ _ _)).eqTrans
    (val_mul hp (pos_of_one_le (fact_pos m)) (pos_of_eq_succ (c := m) (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

export_ipra AnalyticNumberTheory.ValuationMul (p_pos val_congr val_mul val_unique)
