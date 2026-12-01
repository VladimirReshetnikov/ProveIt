import IPRADerivations.AnalyticNumberTheory.GRH.LinearRoots
import IPRADerivations.AnalyticNumberTheory.GRH.FirstLayerRead
import IPRADerivations.AnalyticNumberTheory.GRH.PrimeTest

/-!
# GRH in iPRA, step 46: the first-layer exponent is `gcd(m, p − 1)`

For a prime `p` (the packet's test), `p ≥ 2` and `m ≥ 1`, with `g = gcd(m, p − 1)`,

    factorSum(p, 1, m, p ∸ 1) = g                                      (`first_layer_gcd`),

and so `rootDegree(m, 0, 0, 1, p, 1) = g` (`root_degree_one`, through `GRH/DegreeReduction`'s
reading of `rootDegree` and `GRH/ResidueWord.residue_eq`). By `GRH/FirstLayerRead` the count is
`S(d, w) = Σ_{a<p} divides(p, 1, a, d, w)` (`rootCount`), the number of roots of the monic `(d, w)`.

1. Exponents. For a residue `x`, `x^m ≡ 1` and `x^{p−1} ≡ 1` give `x^g ≡ 1` through Bézout's
   identity `g + s·A = t·B` (`rem_pw_of_comb`, no cancellation needed), and `g ∣ m` gives the
   converse (`rem_pw_of_dvd`). A root of `X^m − 1` is a unit (`unit_of_pw`), so Fermat applies
   (`fermat_root`, from `Fermat.fermat_at` and the inverse of `GRH/InverseStep.inv_unit`).
2. Rows. `divides(p, 1, a, n, p ∸ 1) = 1` exactly when `rootOf(a)^n ≡ 1` (`pw_of_bit`,
   `bit_of_pw`, from `GRH/LinearRoots.res_cyclo`), hence the rows for `m` and `g` agree
   (`row_gcd`) and `S(m) = S(g)` (`count_eq_gcd`).
3. Upper bound: `S(g) = factorSum(p, 1, g, p ∸ 1) ≤ g` (`GRH/FactorBudget.factor_budget`).
4. Lower bound. With `p − 1 = g t`, `X^g ≡ 1` modulo `F = X^g − 1` (`rmod_xg`), so
   `X^{g t} ≡ 1` (`rmod_xw_mul`, with the monomial law `xw_mul`) and `X^{p−1} − 1 ≡ 0`
   (`rmod_cyc_zero`); long division then gives `X^{p−1} − 1 = J · F` with `J` monic of degree
   `u = p − 1 − g` (`cyc_cofactor`, by `GRH/InverseStep.cofactor_full`). Every `a ∈ [1, p − 1]`
   is a root of `X^{p−1} − 1` (Fermat), so by `res_mul` and Euclid's lemma a root of `F` or of
   `J` (`row_cover`); summing, `S(g) + S(u, J) ≥ p − 1` (`count_pair_lower`), and
   `S(u, J) ≤ u` (`count_le_deg`) leaves `S(g) ≥ g` (`count_gcd_lower`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts, monomials and the root count -/

theorem shf_mul (a b : PTm k) : Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp only [Syn.shift, PTm.subst_mul]

theorem subst_pmul {m : Nat} (σ : Fin k → PTm m) (p N a b : PTm k) :
    Syn.subst σ (pmul p N a b) =
      pmul (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ a) (Syn.subst σ b) :=
  subst_four σ mulProg p N a b

theorem shf_rmod (p N d D A : PTm k) :
    Syn.shift (rmod p N d D A) =
      rmod (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift D) (Syn.shift A) :=
  subst_rmod _ p N d D A

/-- A disjunction of two equations, moved into a context with one fresh variable. -/
theorem shift_or_eq {a b c d : PTm k} (h : Γ ⊢[PRAAx] (a ≐ b) ⋎ (c ≐ d)) :
    Γ.map Fm.shift ⊢[PRAAx] (Syn.shift a ≐ Syn.shift b) ⋎ (Syn.shift c ≐ Syn.shift d) := by
  simpa only [Fm.shift, Fm.subst_or, Fm.subst_eq, Syn.shift] using h.shift

/-- Congruence of the monic word in its degree. -/
theorem full_deg_congr {p d d' D : PTm k} (h : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] fullWord p d D ≐ fullWord p d' D := by
  show Γ ⊢[PRAAx] D + succ zero * pw p d ≐ D + succ zero * pw p d'
  exact congrAdd (.eqRefl D) (congrMul (.eqRefl _) (congrAp2 powF h (.eqRefl p)))

/-- `X^0 = 1`. -/
theorem xw_zero_eq (p : PTm k) : Γ ⊢[PRAAx] xw p zero ≐ succ zero :=
  (zero_add _).eqTrans ((congrMul (.eqRefl _) (pw_zero p)).eqTrans (Common.mul_one_right _))

/-- `S(d, w) = Σ_{a<p} divides(p, 1, a, d, w)`: the roots of the monic `(d, w)`. -/
abbrev rootCount (p d w : PTm k) : PTm k := ap2 (sumF linB) p (pairT p (pairT d w))

/-! ## Step 1: exponents -/

/-- `x^A ≡ 1` gives `x^{A s} ≡ 1`. -/
theorem rem_pw_mul_one {p x A : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (h : Γ ⊢[PRAAx] rem (pw x A) p ≐ succ zero) (s : PTm k) :
    Γ ⊢[PRAAx] rem (pw x (A * s)) p ≐ succ zero := by
  have hM : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le (le_trans le_one_two hp2)
  have h1 : Γ ⊢[PRAAx] rem (pw x A) p ≐ rem one p := h.eqTrans (rem_one_p hp2).eqSymm
  exact (congrAp2 remF (pw_pow x A s).eqSymm (.eqRefl p)).eqTrans
    ((Foundations.ChineseRemainder.rem_pow_congr hM h1 s).eqTrans
      ((congrAp2 remF (pw_base_one s) (.eqRefl p)).eqTrans (rem_one_p hp2)))

/-- `m = g c` and `x^g ≡ 1` give `x^m ≡ 1`. -/
theorem rem_pw_of_dvd {p x m g c : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hgm : Γ ⊢[PRAAx] m ≐ g * c) (h : Γ ⊢[PRAAx] rem (pw x g) p ≐ succ zero) :
    Γ ⊢[PRAAx] rem (pw x m) p ≐ succ zero :=
  (congrAp2 remF (congrAp2 powF hgm (.eqRefl x)) (.eqRefl p)).eqTrans (rem_pw_mul_one hp2 h c)

/-- `g + s A = t B` with `x^A ≡ 1` and `x^B ≡ 1` gives `x^g ≡ 1`. -/
theorem rem_pw_of_comb {p x g s A t B : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] rem (pw x A) p ≐ succ zero) (hB : Γ ⊢[PRAAx] rem (pw x B) p ≐ succ zero)
    (e : Γ ⊢[PRAAx] g + s * A ≐ t * B) : Γ ⊢[PRAAx] rem (pw x g) p ≐ succ zero := by
  have hM : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le (le_trans le_one_two hp2)
  have hsA : Γ ⊢[PRAAx] rem (pw x (s * A)) p ≐ rem (succ zero) p :=
    ((congrAp2 remF (congrAp2 powF (mul_comm s A) (.eqRefl x)) (.eqRefl p)).eqTrans
      (rem_pw_mul_one hp2 hA s)).eqTrans (rem_one_p hp2).eqSymm
  have htB : Γ ⊢[PRAAx] rem (pw x (t * B)) p ≐ succ zero :=
    (congrAp2 remF (congrAp2 powF (mul_comm t B) (.eqRefl x)) (.eqRefl p)).eqTrans (rem_pw_mul_one hp2 hB t)
  -- `x^g ≡ x^g · x^{s A} = x^{g + s A} = x^{t B} ≡ 1`.
  have h1 : Γ ⊢[PRAAx] rem (pw x g) p ≐ rem (pw x g * pw x (s * A)) p :=
    (congrAp2 remF (Common.mul_one_right _).eqSymm (.eqRefl p)).eqTrans
      (rem_mul_congr hM (.eqRefl _) hsA.eqSymm)
  exact h1.eqTrans ((congrAp2 remF ((pw_add x g (s * A)).eqSymm.eqTrans (congrAp2 powF e (.eqRefl x)))
    (.eqRefl p)).eqTrans htB)

/-- Both cases of Bézout's identity: `x^m ≡ 1` and `x^n ≡ 1` give `x^g ≡ 1`. -/
theorem rem_pw_bezout {p x m n g s t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hB : Γ ⊢[PRAAx] (g + s * n ≐ t * m) ⋎ (g + t * m ≐ s * n))
    (hm : Γ ⊢[PRAAx] rem (pw x m) p ≐ succ zero) (hn : Γ ⊢[PRAAx] rem (pw x n) p ≐ succ zero) :
    Γ ⊢[PRAAx] rem (pw x g) p ≐ succ zero :=
  .orE hB (rem_pw_of_comb hp2.wk hn.wk hm.wk Prf.hyp0) (rem_pw_of_comb hp2.wk hm.wk hn.wk Prf.hyp0)

/-- Fermat for units: `0 < x < p` gives `x^{p−1} ≡ 1`. -/
theorem fermat_root {p x : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
    (hx0 : Γ ⊢[PRAAx] neg (x ≐ zero)) (hxp : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] rem (pw x (monus p (succ zero))) p ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hinv := inv_unit hp2 hpr hx0 hxp
  have e₁ := eq_add_of_le hp
  have hps : Γ ⊢[PRAAx] p ≐ succ (monus p (succ zero)) := by ipra_lc natEq e₁
  -- `x^{p−1} · x = x^p ≡ x`.
  have hf : Γ ⊢[PRAAx] rem (pw x (monus p (succ zero)) * x) p ≐ rem x p :=
    (congrAp2 remF ((pw_succ x _).eqSymm.eqTrans (congrAp2 powF hps.eqSymm (.eqRefl x))) (.eqRefl p)).eqTrans
      (AnalyticNumberTheory.Fermat.fermat_at hpr x)
  -- Multiply by the inverse `y` of `x`: `x^{p−1} ≡ x^{p−1} (x y) = (x^{p−1} x) y ≡ x y ≡ 1`.
  have h1 : Γ ⊢[PRAAx] rem (pw x (monus p (succ zero)) * (x * PowerResidue.inv x p)) p ≐
      rem (pw x (monus p (succ zero)) * succ zero) p :=
    rem_mul_congr hM (.eqRefl _) (hinv.eqTrans (rem_one_p hp2).eqSymm)
  have h2 : Γ ⊢[PRAAx] rem (pw x (monus p (succ zero)) * (x * PowerResidue.inv x p)) p ≐ succ zero :=
    (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl p)).eqTrans ((rem_mul_congr hM hf (.eqRefl _)).eqTrans hinv)
  exact (congrAp2 remF (Common.mul_one_right _).eqSymm (.eqRefl p)).eqTrans (h1.eqSymm.eqTrans h2)

/-- `x^m ≡ 1` with `m ≥ 1` excludes `x = 0`. -/
theorem unit_of_pw {p x m : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (h : Γ ⊢[PRAAx] rem (pw x m) p ≐ succ zero) : Γ ⊢[PRAAx] neg (x ≐ zero) := by
  refine .impI ?_
  have hms : ((x ≐ zero) :: Γ) ⊢[PRAAx] m ≐ succ (pred m) := (Common.pos_of_one_le hm).wk
  have h0 : ((x ≐ zero) :: Γ) ⊢[PRAAx] pw x m ≐ zero :=
    (congrAp2 powF hms Prf.hyp0).eqTrans ((pw_succ _ _).eqTrans (mul_zero _))
  exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans ((congrAp2 remF h0 (.eqRefl p)).eqTrans (rem_zero_left hp.wk)))

/-- For `1 ≤ a < p` the root `−a` of `X + a` is nonzero. -/
theorem root_ne_zero {p a : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha1 : Γ ⊢[PRAAx] le (succ zero) a)
    (ha : Γ ⊢[PRAAx] lt a p) : Γ ⊢[PRAAx] neg (rootOf p a ≐ zero) := by
  have hM := Common.pos_of_one_le hp
  have e := eq_add_of_le (le_of_lt ha)
  have hlt : Γ ⊢[PRAAx] le (succ (monus p a)) p := by ipra_le sl ha1 with natEq e
  have hr : Γ ⊢[PRAAx] rootOf p a ≐ monus p a := Prf.andE₂ (Division.div_mod_of_lt hM hlt)
  have h1 : Γ ⊢[PRAAx] le (succ zero) (monus p a) := Common.one_le_monus_of_lt a p ha
  exact .impI (lt_zero_absurd _ (le_congr (.eqRefl _) (hr.wk.eqSymm.eqTrans Prf.hyp0) h1.wk))

/-! ## Step 2: the rows for `m` and for `g` agree -/

/-- `1 + (p − 1) ≡ 0`. -/
theorem rem_one_add_pred {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] rem (succ zero + monus p (succ zero)) p ≐ zero := by
  have hM := Common.pos_of_one_le hp
  have e₁ := eq_add_of_le hp
  have e : Γ ⊢[PRAAx] zero + p * succ zero ≐ succ zero + monus p (succ zero) := by ipra_lc natEq e₁
  exact (congrAp2 remF e.eqSymm (.eqRefl p)).eqTrans ((rem_add_mul' hM).eqTrans (rem_zero_left hp))

/-- `(p − 1) + 1 ≡ 0`. -/
theorem rem_pred_add_one {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] rem (monus p (succ zero) + succ zero) p ≐ zero := by
  have hM := Common.pos_of_one_le hp
  have e₁ := eq_add_of_le hp
  have e : Γ ⊢[PRAAx] zero + p * succ zero ≐ monus p (succ zero) + succ zero := by ipra_lc natEq e₁
  exact (congrAp2 remF e.eqSymm (.eqRefl p)).eqTrans ((rem_add_mul' hM).eqTrans (rem_zero_left hp))

/-- `y ≡ 1` gives `y + (p − 1) ≡ 0`. -/
theorem cyc_zero_of_one {p y : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (h : Γ ⊢[PRAAx] rem y p ≐ succ zero) : Γ ⊢[PRAAx] rem (y + monus p (succ zero)) p ≐ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  exact (rem_add_congr hM (h.eqTrans (rem_one_p hp2).eqSymm) (.eqRefl _)).eqTrans (rem_one_add_pred hp)

/-- `y + (p − 1) ≡ 0` gives `y ≡ 1`. -/
theorem one_of_cyc_zero {p y : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (h : Γ ⊢[PRAAx] rem (y + monus p (succ zero)) p ≐ zero) : Γ ⊢[PRAAx] rem y p ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hr : Γ ⊢[PRAAx] lt (rem y p) p := rem_lt _ p hp
  have h' : Γ ⊢[PRAAx] rem (rem y p + monus p (succ zero)) p ≐ zero :=
    (rem_add_congr hM (rem_rem' _ hM) (.eqRefl _)).eqTrans h
  have e₁ := eq_add_of_le hp
  refine .orE (zero_or_succ (rem y p)) ?_ ?_
  · -- `y ≡ 0`: the remainder would be `p − 1 ≠ 0`.
    let Δ : List (Fm PTm k) := (rem y p ≐ zero) :: Γ
    have hr0 : Δ ⊢[PRAAx] rem y p ≐ zero := Prf.hyp0
    have hone : Δ ⊢[PRAAx] le (succ zero) (monus p (succ zero)) :=
      (Common.one_le_monus_of_lt (succ zero) p hp2).wk
    have hz : Δ ⊢[PRAAx] monus p (succ zero) ≐ zero :=
      (Prf.andE₂ (Division.div_mod_of_lt hM.wk (pred_word_lt hp).wk)).eqSymm.eqTrans
        ((congrAp2 remF ((zero_add _).eqSymm.eqTrans (congrAdd hr0.eqSymm (.eqRefl _))) (.eqRefl p)).eqTrans h'.wk)
    exact lt_zero_absurd _ (le_congr (.eqRefl _) hz hone)
  · -- `y ≡ r + 1`: then `y + (p − 1) ≡ r`, so `r = 0`.
    let Δ : List (Fm PTm k) := (rem y p ≐ succ (pred (rem y p))) :: Γ
    have hrs : Δ ⊢[PRAAx] rem y p ≐ succ (pred (rem y p)) := Prf.hyp0
    have e₁' : Δ ⊢[PRAAx] p ≐ succ zero + monus p (succ zero) := e₁.wk
    have hlt : Δ ⊢[PRAAx] lt (pred (rem y p)) p :=
      le_trans (le_congr hrs (.eqRefl _) (le_refl _)) (le_of_lt hr.wk)
    have e : Δ ⊢[PRAAx] rem y p + monus p (succ zero) ≐ pred (rem y p) + p * succ zero := by
      ipra_lc natEq hrs - natEq e₁'
    have h0 : Δ ⊢[PRAAx] pred (rem y p) ≐ zero :=
      (Prf.andE₂ (Division.div_mod_of_lt hM.wk hlt)).eqSymm.eqTrans ((rem_add_mul' hM.wk).eqSymm.eqTrans
        ((congrAp2 remF e (.eqRefl p)).eqSymm.eqTrans h'.wk))
    exact hrs.eqTrans (congrSucc h0)

/-- `divides(p, 1, a, n, p ∸ 1) = 1` gives `rootOf(a)^n ≡ 1`. -/
theorem pw_of_bit {p a n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hn : Γ ⊢[PRAAx] le (succ zero) n)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a n (monus p (succ zero))) ≐ succ zero) :
    Γ ⊢[PRAAx] rem (pw (rootOf p a) n) p ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p n) := lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hn)
  have hN : Γ ⊢[PRAAx] le (succ (succ n)) (succ (succ n)) := le_refl _
  exact one_of_cyc_zero hp2 ((res_cyclo hp2 ha hn hN).eqSymm.eqTrans (res_of_divides hp2 ha hw hN hdiv))

/-- `rootOf(a)^n ≡ 1` gives `divides(p, 1, a, n, p ∸ 1) = 1`. -/
theorem bit_of_pw {p a n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hn : Γ ⊢[PRAAx] le (succ zero) n) (h : Γ ⊢[PRAAx] rem (pw (rootOf p a) n) p ≐ succ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a n (monus p (succ zero))) ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p n) := lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hn)
  have hN : Γ ⊢[PRAAx] le (succ (succ n)) (succ (succ n)) := le_refl _
  exact divides_of_res hp2 ha hn hw hN ((res_cyclo hp2 ha hn hN).eqTrans (cyc_zero_of_one hp2 h))

/-- Two bits that are `1` together are equal. -/
theorem bit_eq_of_imp {x y : PTm k} (hx : Γ ⊢[PRAAx] le x (succ zero)) (hy : Γ ⊢[PRAAx] le y (succ zero))
    (hxy : Γ ⊢[PRAAx] (x ≐ succ zero) ⟶ (y ≐ succ zero))
    (hyx : Γ ⊢[PRAAx] (y ≐ succ zero) ⟶ (x ≐ succ zero)) : Γ ⊢[PRAAx] x ≐ y := by
  refine .orE (bit_cases hx) ?_ ?_
  · refine .orE (bit_cases hy.wk) ?_ ?_
    · have h1 : ((y ≐ zero) :: (x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp1
      have h2 : ((y ≐ zero) :: (x ≐ zero) :: Γ) ⊢[PRAAx] y ≐ zero := Prf.hyp0
      exact h1.eqTrans h2.eqSymm
    · have h1 : ((y ≐ succ zero) :: (x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp1
      have h2 : ((y ≐ succ zero) :: (x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ succ zero := .impE hyx.wk.wk Prf.hyp0
      exact succ_ne_zero' _ (h2.eqSymm.eqTrans h1)
  · refine .orE (bit_cases hy.wk) ?_ ?_
    · have h1 : ((y ≐ zero) :: (x ≐ succ zero) :: Γ) ⊢[PRAAx] y ≐ zero := Prf.hyp0
      have h2 : ((y ≐ zero) :: (x ≐ succ zero) :: Γ) ⊢[PRAAx] y ≐ succ zero := .impE hxy.wk.wk Prf.hyp1
      exact succ_ne_zero' _ (h2.eqSymm.eqTrans h1)
    · have h1 : ((y ≐ succ zero) :: (x ≐ succ zero) :: Γ) ⊢[PRAAx] x ≐ succ zero := Prf.hyp1
      have h2 : ((y ≐ succ zero) :: (x ≐ succ zero) :: Γ) ⊢[PRAAx] y ≐ succ zero := Prf.hyp0
      exact h1.eqTrans h2.eqSymm

/-- For `m = g c` and a Bézout relation between `g`, `m` and `p − 1`, the rows of `X^m − 1` and
`X^g − 1` agree. -/
theorem row_gcd {p m g c s t a : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) (hg1 : Γ ⊢[PRAAx] le (succ zero) g) (hgm : Γ ⊢[PRAAx] m ≐ g * c)
    (hB : Γ ⊢[PRAAx] (g + s * monus p (succ zero) ≐ t * m) ⋎ (g + t * m ≐ s * monus p (succ zero)))
    (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a m (monus p (succ zero))) ≐
      app PacketPolynomial.divides (five p (succ zero) a g (monus p (succ zero))) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine bit_eq_of_imp (divides_le_one _ _ _ _ _) (divides_le_one _ _ _ _ _) (.impI ?_) (.impI ?_)
  · -- A root of `X^m − 1` is a unit, hence a root of `X^{p−1} − 1`, hence of `X^g − 1`.
    let Δ : List (Fm PTm k) :=
      (app PacketPolynomial.divides (five p (succ zero) a m (monus p (succ zero))) ≐ succ zero) :: Γ
    have hxm : Δ ⊢[PRAAx] rem (pw (rootOf p a) m) p ≐ succ zero := pw_of_bit hp2.wk ha.wk hm.wk Prf.hyp0
    have hx0 : Δ ⊢[PRAAx] neg (rootOf p a ≐ zero) := unit_of_pw hp.wk hm.wk hxm
    have hxn : Δ ⊢[PRAAx] rem (pw (rootOf p a) (monus p (succ zero))) p ≐ succ zero :=
      fermat_root hp2.wk hpr.wk hx0 (rem_lt _ p hp.wk)
    exact bit_of_pw hp2.wk ha.wk hg1.wk (rem_pw_bezout hp2.wk hB.wk hxm hxn)
  · -- `g ∣ m`.
    let Δ : List (Fm PTm k) :=
      (app PacketPolynomial.divides (five p (succ zero) a g (monus p (succ zero))) ≐ succ zero) :: Γ
    have hxg : Δ ⊢[PRAAx] rem (pw (rootOf p a) g) p ≐ succ zero := pw_of_bit hp2.wk ha.wk hg1.wk Prf.hyp0
    exact bit_of_pw hp2.wk ha.wk hm.wk (rem_pw_of_dvd hp2.wk hgm.wk hxg)

/-- `S(m, p ∸ 1) = S(g, p ∸ 1)`. -/
theorem count_eq_gcd {p m g c s t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpr : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g) (hgm : Γ ⊢[PRAAx] m ≐ g * c)
    (hB : Γ ⊢[PRAAx] (g + s * monus p (succ zero) ≐ t * m) ⋎ (g + t * m ≐ s * monus p (succ zero))) :
    Γ ⊢[PRAAx] rootCount p m (monus p (succ zero)) ≐ rootCount p g (monus p (succ zero)) := by
  refine sum_congr_bounded linB linB _ _ p (.allI (.impI ?_))
  have eX : ∀ d : PTm k, Syn.shift (pairT p (pairT d (monus p (succ zero)))) =
      pairT (Syn.shift p) (pairT (Syn.shift d) (monus (Syn.shift p) (succ zero))) := fun d => by
    simp only [shift_pairT, sh_monus, shift_succ'', shf_zero]
  rw [eX m, eX g]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift p) :: Γ.map Fm.shift
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
  have hprs : Δ ⊢[PRAAx] Primes.prime (Syn.shift p) := (AnalyticNumberTheory.Fermat.prime_shift hpr).wk
  have hms : Δ ⊢[PRAAx] le (succ zero) (Syn.shift m) := (Order.shift_one_le hm).wk
  have hg1s : Δ ⊢[PRAAx] le (succ zero) (Syn.shift g) := (Order.shift_one_le hg1).wk
  have hgms : Δ ⊢[PRAAx] Syn.shift m ≐ Syn.shift g * Syn.shift c := by
    have h := Order.shift_eq hgm
    rw [shf_mul] at h
    exact h.wk
  have hBs : Δ ⊢[PRAAx]
      (Syn.shift g + Syn.shift s * monus (Syn.shift p) (succ zero) ≐ Syn.shift t * Syn.shift m) ⋎
        (Syn.shift g + Syn.shift t * Syn.shift m ≐ Syn.shift s * monus (Syn.shift p) (succ zero)) := by
    have h := shift_or_eq hB
    simp only [shf_add, shf_mul, sh_monus, shift_succ'', shf_zero] at h
    exact h.wk
  have ha : Δ ⊢[PRAAx] lt (var 0) (Syn.shift p) := Prf.hyp0
  exact (lin_term _ _ _ _).eqTrans ((row_gcd hp2s hprs hms hg1s hgms hBs ha).eqTrans (lin_term _ _ _ _).eqSymm)

/-! ## Step 4a: `X^g − 1` divides `X^{p−1} − 1` -/

/-- `X^s · X^n = X^{s+n}` at width `N ≥ s + n + 2`. -/
theorem xw_mul {p N s n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hN : Γ ⊢[PRAAx] le (succ (succ (s + n))) N) :
    Γ ⊢[PRAAx] pmul p N (xw p s) (xw p n) ≐ xw p (s + n) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  let P : Fm PTm (k + 1) :=
    pmul (Syn.shift p) (Syn.shift N) (xw (Syn.shift p) (var 0)) (xw (Syn.shift p) (Syn.shift n)) ≐
      xw (Syn.shift p) (var 0 + Syn.shift n)
  -- At `0`: `1 · X^n = X^n`.
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Fm.subst_eq, subst_pmul, subst_xw, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    have hnN : Γ ⊢[PRAAx] le (succ n) N := by ipra_le sl hN + 𝔞 s + 1
    have hxn : Γ ⊢[PRAAx] lt (xw p n) (pw p N) :=
      lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp n)) (pw_le_pw_exp hp hnN)
    exact (four_congr mulProg (.eqRefl _) (.eqRefl _) (xw_zero_eq p) (.eqRefl _)).eqTrans
      ((pmul_one_left p N _ hp2 hxn).eqTrans (full_deg_congr (zero_add n).eqSymm))
  -- Each step: `X^{i+1} X^n = X (X^i X^n) = X X^{i+n} = X^{i+n+1}`.
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift s) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Fm.subst_eq, subst_pmul, subst_xw, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift s) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] pmul (Syn.shift p) (Syn.shift N) (xw (Syn.shift p) (var 0)) (xw (Syn.shift p) (Syn.shift n)) ≐
        xw (Syn.shift p) (var 0 + Syn.shift n) := Prf.hyp1
    have hv : Δ ⊢[PRAAx] lt (var 0) (Syn.shift s) := Prf.hyp0
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := le_trans le_one_two hp2s
    have hNs : Δ ⊢[PRAAx] le (succ (succ (Syn.shift s + Syn.shift n))) (Syn.shift N) := by
      have h := Order.shift_le hN
      simp only [shift_succ'', shf_add] at h
      exact h.wk.wk
    have hNi : Δ ⊢[PRAAx] le (succ (succ (var 0))) (Syn.shift N) := by
      ipra_le sl hv + sl hNs + 𝔞 (Syn.shift n) + 1
    have hNin : Δ ⊢[PRAAx] le (succ (succ (var 0 + Syn.shift n))) (Syn.shift N) := by
      ipra_le sl hv + sl hNs + 1
    have e : Δ ⊢[PRAAx] succ (var 0 + Syn.shift n) ≐ succ (var 0) + Syn.shift n := by ipra_ring
    exact (four_congr mulProg (.eqRefl _) (.eqRefl _) (xw_succ hp2s hNi).eqSymm (.eqRefl _)).eqTrans
      ((pmul_assoc _ _ _ _ _ hps).eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) ih).eqTrans
        ((xw_succ hp2s hNin).eqTrans (full_deg_congr e))))
  have h := qfIndAtMost (P := P) (le_refl s) trivial base step
  simp only [P, Fm.subst_eq, subst_pmul, subst_xw, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

/-- `X^g ≡ 1` modulo `F = X^g − 1`: `X^g = 1 + 1 · F`. -/
theorem rmod_xg {p N g : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgp : Γ ⊢[PRAAx] le g (monus p (succ zero))) (hN : Γ ⊢[PRAAx] le (succ p) N) :
    Γ ⊢[PRAAx] rmod p N g (monus p (succ zero)) (xw p g) ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hpm := pred_word_lt hp
  have e₁ := eq_add_of_le hp
  have hD : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le hpm (le_base_pw hg1)
  have hgN' : Γ ⊢[PRAAx] le (succ g) N := by ipra_le sl hgp + sl hN + 1 with natEq e₁
  have hgN : Γ ⊢[PRAAx] le g N := le_trans (le_succ_self g) hgN'
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans (Order.succ_le_succ (zero_le g)) hgN'
  have h1p : Γ ⊢[PRAAx] lt (succ zero) p := hp2
  have hXN : Γ ⊢[PRAAx] lt (xw p g) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp g)) (pw_le_pw_exp hp hgN')
  have hFN : Γ ⊢[PRAAx] lt (fullWord p g (monus p (succ zero))) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 hD) (pw_le_pw_exp hp hgN')
  have hB : Γ ⊢[PRAAx] lt (succ zero) (pw p (monus N g)) :=
    lt_of_lt_of_le h1p (le_base_pw (Common.one_le_monus_of_lt g N hgN'))
  have hR : Γ ⊢[PRAAx] lt (succ zero) (pw p g) := lt_of_lt_of_le h1p (le_base_pw hg1)
  refine rmod_eq_of_split hp2 hD hgN hXN hB hR ?_
  -- `1 + (X^g + (p − 1)) = X^g + ((p − 1) + 1) = X^g + 0`.
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    ((pmul_one_left p N _ hp2 hFN).eqTrans (cyc_word hp2 hg1 hgN'))).eqTrans ?_
  refine (padd_comm _ _ hp _ _).eqTrans ((padd_assoc _ _ hp _ _ _).eqTrans ?_)
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    ((padd_low_word hp hpm h1p hN1).eqTrans (rem_pred_add_one hp))).eqTrans ?_
  exact padd_zero_right _ _ hp hXN

/-- If `X^g ≡ 1` modulo the monic `(g, D)`, then `X^{g t} ≡ 1`, at width `N ≥ g t + 2`. -/
theorem rmod_xw_mul {p N g D t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g) (hD : Γ ⊢[PRAAx] lt D (pw p g)) (hgN : Γ ⊢[PRAAx] le g N)
    (hN : Γ ⊢[PRAAx] le (succ (succ (g * t))) N) (hc : Γ ⊢[PRAAx] rmod p N g D (xw p g) ≐ succ zero) :
    Γ ⊢[PRAAx] rmod p N g D (xw p (g * t)) ≐ succ zero := by
  let P : Fm PTm (k + 1) :=
    rmod (Syn.shift p) (Syn.shift N) (Syn.shift g) (Syn.shift D) (xw (Syn.shift p) (Syn.shift g * var 0)) ≐
      succ zero
  -- At `0`: `X^0 = 1` is its own residue.
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have h1 : Γ ⊢[PRAAx] lt (succ zero) (pw p g) :=
      lt_of_lt_of_le (hp2 : Γ ⊢[PRAAx] lt (succ zero) p) (le_base_pw hg1)
    exact (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((full_deg_congr (mul_zero g)).eqTrans (xw_zero_eq p)) (.eqRefl _)).eqTrans (rmod_low hp2 hD hgN h1)
  -- Each step: `X^{g(i+1)} = X^g · X^{g i}`, and `X^g` may be reduced to `1` first.
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift t) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift t) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] rmod (Syn.shift p) (Syn.shift N) (Syn.shift g) (Syn.shift D)
        (xw (Syn.shift p) (Syn.shift g * var 0)) ≐ succ zero := Prf.hyp1
    have hv : Δ ⊢[PRAAx] lt (var 0) (Syn.shift t) := Prf.hyp0
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := le_trans le_one_two hp2s
    have hDs : Δ ⊢[PRAAx] lt (Syn.shift D) (pw (Syn.shift p) (Syn.shift g)) := by
      have h := Order.shift_lt hD
      rw [shf_pw] at h
      exact h.wk.wk
    have hgNs : Δ ⊢[PRAAx] le (Syn.shift g) (Syn.shift N) := (Order.shift_le hgN).wk.wk
    have hNs : Δ ⊢[PRAAx] le (succ (succ (Syn.shift g * Syn.shift t))) (Syn.shift N) := by
      have h := Order.shift_le hN
      simp only [shift_succ'', shf_mul] at h
      exact h.wk.wk
    have hcs : Δ ⊢[PRAAx] rmod (Syn.shift p) (Syn.shift N) (Syn.shift g) (Syn.shift D)
        (xw (Syn.shift p) (Syn.shift g)) ≐ succ zero := by
      have h := Order.shift_eq hc
      rw [shf_rmod, shf_xw, shift_succ'', shf_zero] at h
      exact h.wk.wk
    -- Widths.
    have hmulN : Δ ⊢[PRAAx] le (succ (succ (Syn.shift g * var 0 + Syn.shift g))) (Syn.shift N) := by
      ipra_le sl hNs + 𝔞 (Syn.shift g) * sl hv
    have huv : Δ ⊢[PRAAx] le (Syn.shift g + succ zero + succ (Syn.shift g * var 0)) (Syn.shift N) := by
      ipra_le sl hNs + 𝔞 (Syn.shift g) * sl hv
    have hYN : Δ ⊢[PRAAx] le (succ (Syn.shift g * var 0)) (Syn.shift N) := by
      ipra_le sl hNs + 𝔞 (Syn.shift g) * sl hv + 𝔞 (Syn.shift g) + 1
    have eg : Δ ⊢[PRAAx] succ (Syn.shift g) ≐ Syn.shift g + succ zero := by ipra_ring
    have hX : Δ ⊢[PRAAx] lt (xw (Syn.shift p) (Syn.shift g)) (pw (Syn.shift p) (Syn.shift g + succ zero)) :=
      lt_congr (.eqRefl _) (congrAp2 powF eg (.eqRefl _)) (full_lt hp2s (zero_lt_pw hps _))
    have hY : Δ ⊢[PRAAx] lt (xw (Syn.shift p) (Syn.shift g * var 0))
        (pw (Syn.shift p) (succ (Syn.shift g * var 0))) := full_lt hp2s (zero_lt_pw hps _)
    have hYN' : Δ ⊢[PRAAx] lt (xw (Syn.shift p) (Syn.shift g * var 0)) (pw (Syn.shift p) (Syn.shift N)) :=
      lt_of_lt_of_le hY (pw_le_pw_exp hps hYN)
    have hsplit : Δ ⊢[PRAAx] xw (Syn.shift p) (Syn.shift g * succ (var 0)) ≐
        pmul (Syn.shift p) (Syn.shift N) (xw (Syn.shift p) (Syn.shift g)) (xw (Syn.shift p) (Syn.shift g * var 0)) :=
      (full_deg_congr (mul_succ _ _)).eqTrans ((xw_mul hp2s hmulN).eqSymm.eqTrans (pmul_comm _ _ _ _ hps))
    refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) hsplit (.eqRefl _)).eqTrans ?_
    refine (red_mul hp2s hDs hgNs hX hY huv).eqTrans ?_
    refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((four_congr mulProg (.eqRefl _) (.eqRefl _) hcs (.eqRefl _)).eqTrans
        (pmul_one_left _ _ _ hp2s hYN')) (.eqRefl _)).eqTrans ?_
    exact ih
  have h := qfIndAtMost (P := P) (le_refl t) trivial base step
  simp only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-- With `p − 1 = g t`: `X^{p−1} − 1 ≡ 0` modulo `X^g − 1`. -/
theorem rmod_cyc_zero {p N g t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgt : Γ ⊢[PRAAx] monus p (succ zero) ≐ g * t) (hgp : Γ ⊢[PRAAx] le g (monus p (succ zero)))
    (hN : Γ ⊢[PRAAx] le (succ p) N) :
    Γ ⊢[PRAAx] rmod p N g (monus p (succ zero)) (fullWord p (monus p (succ zero)) (monus p (succ zero))) ≐
      zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hpm := pred_word_lt hp
  have hpm1 : Γ ⊢[PRAAx] le (succ zero) (monus p (succ zero)) := Common.one_le_monus_of_lt (succ zero) p hp2
  have e₁ := eq_add_of_le hp
  have hD : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le hpm (le_base_pw hg1)
  have hgN' : Γ ⊢[PRAAx] le (succ g) N := by ipra_le sl hgp + sl hN + 1 with natEq e₁
  have hgN : Γ ⊢[PRAAx] le g N := le_trans (le_succ_self g) hgN'
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans (Order.succ_le_succ (zero_le g)) hgN'
  have hpN : Γ ⊢[PRAAx] le (succ (monus p (succ zero))) N := by ipra_le sl hN + 1 with natEq e₁
  have hN2 : Γ ⊢[PRAAx] le (succ (succ (g * t))) N := by ipra_le sl hN with natEq e₁ + natEq hgt
  have hXN : Γ ⊢[PRAAx] lt (xw p (monus p (succ zero))) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp _)) (pw_le_pw_exp hp hpN)
  have hDN : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p N) := lt_of_lt_of_le hpm (le_base_pw hN1)
  have h1p : Γ ⊢[PRAAx] lt (succ zero) p := hp2
  have hX : Γ ⊢[PRAAx] rmod p N g (monus p (succ zero)) (xw p (monus p (succ zero))) ≐ succ zero :=
    (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (full_deg_congr hgt) (.eqRefl _)).eqTrans
      (rmod_xw_mul hp2 hg1 hD hgN hN2 (rmod_xg hp2 hg1 hgp hN))
  -- `X^{p−1} − 1 = X^{p−1} + (p − 1)`, with residue `1 + (p − 1) ≡ 0`.
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (cyc_word hp2 hpm1 hpN) (.eqRefl _)).eqTrans ?_
  refine (red_add hp2 hD hgN hXN hDN).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) hX (rmod_low hp2 hD hgN hD)).eqTrans ?_
  exact (padd_low_word hp h1p hpm hN1).eqTrans (rem_one_add_pred hp)

/-- The quotient of `X^{p−1} − 1` by `X^g − 1` at width `N`. -/
abbrev cycQ (p N g : PTm k) : PTm k :=
  qmod p N g (monus p (succ zero)) (fullWord p (monus p (succ zero)) (monus p (succ zero)))
/-- Its degree `p − 1 − g`. -/
abbrev cycU (p g : PTm k) : PTm k := monus (monus p (succ zero)) g
/-- Its lower word. -/
abbrev cycW (p N g : PTm k) : PTm k := rem (cycQ p N g) (pw p (cycU p g))

/-- `X^{p−1} − 1 = J · (X^g − 1)` with `J` the monic of degree `p − 1 − g` and lower word `cycW`. -/
theorem cyc_cofactor {p N g t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hgt : Γ ⊢[PRAAx] monus p (succ zero) ≐ g * t) (hgp : Γ ⊢[PRAAx] le g (monus p (succ zero)))
    (hN : Γ ⊢[PRAAx] le (succ p) N) :
    Γ ⊢[PRAAx] pmul p N (fullWord p (cycU p g) (cycW p N g)) (fullWord p g (monus p (succ zero))) ≐
      fullWord p (monus p (succ zero)) (monus p (succ zero)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hpm := pred_word_lt hp
  have hpm1 : Γ ⊢[PRAAx] le (succ zero) (monus p (succ zero)) := Common.one_le_monus_of_lt (succ zero) p hp2
  have e₁ := eq_add_of_le hp
  have hD : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le hpm (le_base_pw hg1)
  have hDd : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p (monus p (succ zero))) :=
    lt_of_lt_of_le hpm (le_base_pw hpm1)
  have hgN' : Γ ⊢[PRAAx] le (succ g) N := by ipra_le sl hgp + sl hN + 1 with natEq e₁
  have hgN : Γ ⊢[PRAAx] le g N := le_trans (le_succ_self g) hgN'
  have hpN : Γ ⊢[PRAAx] le (succ (monus p (succ zero))) N := by ipra_le sl hN + 1 with natEq e₁
  have hAN : Γ ⊢[PRAAx] lt (fullWord p (monus p (succ zero)) (monus p (succ zero))) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 hDd) (pw_le_pw_exp hp hpN)
  have hr0 := rmod_cyc_zero hp2 hg1 hgt hgp hN
  -- `Q · F = A`, from the division `A = rmod A + Q · F` with `rmod A = 0`.
  have hQF : Γ ⊢[PRAAx] pmul p N (cycQ p N g) (fullWord p g (monus p (succ zero))) ≐
      fullWord p (monus p (succ zero)) (monus p (succ zero)) :=
    (padd_zero_right _ _ hp (pmul_lt _ _ _ _ hp)).eqSymm.eqTrans ((padd_comm _ _ hp _ _).eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) hr0.eqSymm (.eqRefl _)).eqTrans (msplit hp2 hD hgN _ hAN)))
  -- `Q` is the monic of degree `p − 1 − g`.
  have eN := eq_add_of_le hgN
  have ep := eq_add_of_le hgp
  have hwN : Γ ⊢[PRAAx] le (monus N g + g) N := le_congr (eN.eqTrans (add_comm _ _)) (.eqRefl _) (le_refl N)
  have hvw : Γ ⊢[PRAAx] le (succ (monus (monus p (succ zero)) g)) (monus N g) := by
    ipra_le sl hN + 1 with natEq e₁ + natEq ep - natEq eN
  have hQ := cofactor_full hp2 hD hDd hgp hpN (qmod_lt hp2 hD hgN _) hwN hvw hQF
  exact (four_congr mulProg (.eqRefl _) (.eqRefl _) hQ.eqSymm (.eqRefl _)).eqTrans hQF

/-! ## Steps 4b–4e: every `a ≥ 1` is a root of `X^g − 1` or of `J` -/

theorem zero_of_dvd_lt {p r c : PTm k} (hM : Γ ⊢[PRAAx] p ≐ succ c) (hr : Γ ⊢[PRAAx] lt r p)
    (h : Γ ⊢[PRAAx] rem r p ≐ zero) : Γ ⊢[PRAAx] r ≐ zero :=
  (Prf.andE₂ (Division.div_mod_of_lt hM hr)).eqSymm.eqTrans h

/-- Residue `0` modulo `X + a` gives the divisibility bit, in every degree `u` (in degree `0` the
word is a nonzero constant, so the premise is contradictory). -/
theorem bit_of_res {p N a u W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) (hN : Γ ⊢[PRAAx] le (succ (succ u)) N)
    (hres : Γ ⊢[PRAAx] resL p N a (fullWord p u W) ≐ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a u W) ≐ succ zero := by
  refine .orE (lt_or_le zero u) ?_ ?_
  · have hu : (lt zero u :: Γ) ⊢[PRAAx] le (succ zero) u := Prf.hyp0
    exact divides_of_res hp2.wk ha.wk hu hW.wk hN.wk hres.wk
  · let Δ : List (Fm PTm k) := le u zero :: Γ
    have hp : Δ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2.wk
    have hu : Δ ⊢[PRAAx] le u zero := Prf.hyp0
    have hN1 : Δ ⊢[PRAAx] le (succ zero) N :=
      le_trans (Order.succ_le_succ (zero_le u)) (le_trans (le_succ_self _) hN.wk)
    have hc : Δ ⊢[PRAAx] lt (fullWord p u W) p :=
      lt_of_lt_of_le (full_lt hp2.wk hW.wk)
        (le_congr (.eqRefl _) (pw_one p) (pw_le_pw_exp hp (Order.succ_le_succ hu)))
    have h1 : Δ ⊢[PRAAx] le (succ zero) (fullWord p u W) :=
      le_trans (pw_one_le hp u)
        (le_congr (.eqRefl _) (congrAdd (.eqRefl W) (one_mul _).eqSymm) (le_add_left (pw p u) W))
    exact lt_zero_absurd _ (le_congr (.eqRefl _) ((res_const hp2.wk ha.wk hN1 hc).eqSymm.eqTrans hres.wk) h1)

/-- For `1 ≤ a < p`: `X + a` divides `X^g − 1` or `J`, where `J · (X^g − 1) = X^{p−1} − 1`. -/
theorem row_cover {p g u W N a : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpr : Γ ⊢[PRAAx] Primes.prime p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) (hug : Γ ⊢[PRAAx] monus p (succ zero) ≐ u + g)
    (hN : Γ ⊢[PRAAx] le (succ p) N)
    (hJF : Γ ⊢[PRAAx] pmul p N (fullWord p u W) (fullWord p g (monus p (succ zero))) ≐
      fullWord p (monus p (succ zero)) (monus p (succ zero)))
    (ha1 : Γ ⊢[PRAAx] le (succ zero) a) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.divides (five p (succ zero) a g (monus p (succ zero))) +
      app PacketPolynomial.divides (five p (succ zero) a u W)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hpm := pred_word_lt hp
  have hpm1 : Γ ⊢[PRAAx] le (succ zero) (monus p (succ zero)) := Common.one_le_monus_of_lt (succ zero) p hp2
  have e₁ := eq_add_of_le hp
  have hgw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p g) := lt_of_lt_of_le hpm (le_base_pw hg1)
  -- Working widths.
  have hNp : Γ ⊢[PRAAx] le (succ (succ (monus p (succ zero)))) N := by ipra_le sl hN with natEq e₁
  have hNu : Γ ⊢[PRAAx] le (succ (succ u)) N := by ipra_le sl hN + sl hg1 + 1 with natEq e₁ + natEq hug
  have hNg : Γ ⊢[PRAAx] le (succ (succ g)) N := by ipra_le sl hN + 𝔞 u with natEq e₁ + natEq hug
  have huv : Γ ⊢[PRAAx] le (succ zero + u + succ g) N := by ipra_le sl hN with natEq e₁ + natEq hug
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N :=
    le_trans (Order.succ_le_succ (zero_le g)) (le_trans (le_succ_self _) hNg)
  have hJ : Γ ⊢[PRAAx] lt (fullWord p u W) (pw p (succ u)) := full_lt hp2 hW
  have hF : Γ ⊢[PRAAx] lt (fullWord p g (monus p (succ zero))) (pw p (succ g)) := full_lt hp2 hgw
  have hJN : Γ ⊢[PRAAx] lt (fullWord p u W) (pw p N) :=
    lt_of_lt_of_le hJ (pw_le_pw_exp hp (le_trans (le_succ_self _) hNu))
  have hFN : Γ ⊢[PRAAx] lt (fullWord p g (monus p (succ zero))) (pw p N) :=
    lt_of_lt_of_le hF (pw_le_pw_exp hp (le_trans (le_succ_self _) hNg))
  -- The root `−a` is a unit, so Fermat kills `X^{p−1} − 1` at it.
  have hx0 := root_ne_zero hp ha1 ha
  have hA : Γ ⊢[PRAAx] resL p N a (fullWord p (monus p (succ zero)) (monus p (succ zero))) ≐ zero :=
    (res_cyclo hp2 ha hpm1 hNp).eqTrans (cyc_zero_of_one hp2 (fermat_root hp2 hpr hx0 (rem_lt _ p hp)))
  -- `res(J) · res(F) ≡ res(J F) = 0`.
  have e1u : Γ ⊢[PRAAx] succ u ≐ succ zero + u := by ipra_ring
  have hJ1 : Γ ⊢[PRAAx] lt (fullWord p u W) (pw p (succ zero + u)) :=
    lt_congr (.eqRefl _) (congrAp2 powF e1u (.eqRefl p)) hJ
  have hprod : Γ ⊢[PRAAx]
      rem (resL p N a (fullWord p u W) * resL p N a (fullWord p g (monus p (succ zero)))) p ≐ zero :=
    (res_mul hp2 ha hJ1 hF huv).eqSymm.eqTrans
      ((remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) hJF (.eqRefl _)).eqTrans hA)
  refine .orE (euclid_lemma_at hpr hprod) ?_ ?_
  · -- `X + a` divides `J`.
    have hr : (dvd p (resL p N a (fullWord p u W)) :: Γ) ⊢[PRAAx] resL p N a (fullWord p u W) ≐ zero :=
      zero_of_dvd_lt hM.wk (res_lt hp2.wk ha.wk hN1.wk hJN.wk) Prf.hyp0
    have hb := bit_of_res hp2.wk ha.wk hW.wk hNu.wk hr
    exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) hb.eqSymm) (le_add_left _ _)
  · -- `X + a` divides `X^g − 1`.
    have hr : (dvd p (resL p N a (fullWord p g (monus p (succ zero)))) :: Γ) ⊢[PRAAx]
        resL p N a (fullWord p g (monus p (succ zero))) ≐ zero :=
      zero_of_dvd_lt hM.wk (res_lt hp2.wk ha.wk hN1.wk hFN.wk) Prf.hyp0
    have hb := divides_of_res hp2.wk ha.wk hg1.wk hgw.wk hNg.wk hr
    exact le_congr (.eqRefl _) (congrAdd hb.eqSymm (.eqRefl _)) (le_add_right _ _)

/-- `row_cover` with the terms read off the packed parameters. -/
theorem row_cover_inst {p g u W N a : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpr : Γ ⊢[PRAAx] Primes.prime p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) (hug : Γ ⊢[PRAAx] monus p (succ zero) ≐ u + g)
    (hN : Γ ⊢[PRAAx] le (succ p) N)
    (hJF : Γ ⊢[PRAAx] pmul p N (fullWord p u W) (fullWord p g (monus p (succ zero))) ≐
      fullWord p (monus p (succ zero)) (monus p (succ zero)))
    (ha1 : Γ ⊢[PRAAx] le (succ zero) a) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] le (succ zero) (inst2 linB a (pairT p (pairT g (monus p (succ zero)))) +
      inst2 linB a (pairT p (pairT u W))) :=
  le_congr (.eqRefl _) (congrAdd (lin_term p g (monus p (succ zero)) a).eqSymm (lin_term p u W a).eqSymm)
    (row_cover hp2 hpr hg1 hW hug hN hJF ha1 ha)

theorem step_add {v A B a b : PTm k} (ih : Γ ⊢[PRAAx] le v (A + B))
    (row : Γ ⊢[PRAAx] le (succ zero) (a + b)) : Γ ⊢[PRAAx] le (succ v) ((A + a) + (B + b)) := by
  ipra_le sl ih + sl row

/-- `S(g, p ∸ 1) + S(u, W) ≥ p − 1`: summing `row_cover` over `1 ≤ a ≤ p − 1`. -/
theorem count_pair_lower {p g u W N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpr : Γ ⊢[PRAAx] Primes.prime p) (hg1 : Γ ⊢[PRAAx] le (succ zero) g)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) (hug : Γ ⊢[PRAAx] monus p (succ zero) ≐ u + g)
    (hN : Γ ⊢[PRAAx] le (succ p) N)
    (hJF : Γ ⊢[PRAAx] pmul p N (fullWord p u W) (fullWord p g (monus p (succ zero))) ≐
      fullWord p (monus p (succ zero)) (monus p (succ zero))) :
    Γ ⊢[PRAAx] le (monus p (succ zero)) (rootCount p g (monus p (succ zero)) + rootCount p u W) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have eXg : Syn.shift (pairT p (pairT g (monus p (succ zero)))) =
      pairT (Syn.shift p) (pairT (Syn.shift g) (monus (Syn.shift p) (succ zero))) := by
    simp only [shift_pairT, sh_monus, shift_succ'', shf_zero]
  have eXJ : Syn.shift (pairT p (pairT u W)) = pairT (Syn.shift p) (pairT (Syn.shift u) (Syn.shift W)) := by
    simp only [shift_pairT]
  -- `P(i)`: the rows `a ≤ i` carry at least `i` roots.
  let P : Fm PTm (k + 1) :=
    le (var 0) (ap2 (sumF linB) (succ (var 0)) (Syn.shift (pairT p (pairT g (monus p (succ zero))))) +
      ap2 (sumF linB) (succ (var 0)) (Syn.shift (pairT p (pairT u W))))
  have hP : P.QF := le_QF _ _
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_le, PTm.subst_add, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact zero_le _
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (monus p (succ zero))) ⟶
      P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, subst_le, PTm.subst_add, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (monus p (succ zero))) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] le (var 0)
        (ap2 (sumF linB) (succ (var 0)) (Syn.shift (pairT p (pairT g (monus p (succ zero))))) +
          ap2 (sumF linB) (succ (var 0)) (Syn.shift (pairT p (pairT u W)))) := Prf.hyp1
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := le_trans le_one_two hp2s
    have hprs : Δ ⊢[PRAAx] Primes.prime (Syn.shift p) := (AnalyticNumberTheory.Fermat.prime_shift hpr).wk.wk
    have hg1s : Δ ⊢[PRAAx] le (succ zero) (Syn.shift g) := (Order.shift_one_le hg1).wk.wk
    have hWs : Δ ⊢[PRAAx] lt (Syn.shift W) (pw (Syn.shift p) (Syn.shift u)) := by
      have h := Order.shift_lt hW
      rw [shf_pw] at h
      exact h.wk.wk
    have hugs : Δ ⊢[PRAAx] monus (Syn.shift p) (succ zero) ≐ Syn.shift u + Syn.shift g := by
      have h := Order.shift_eq hug
      simp only [sh_monus, shift_succ'', shf_zero, shf_add] at h
      exact h.wk.wk
    have hNs : Δ ⊢[PRAAx] le (succ (Syn.shift p)) (Syn.shift N) := by
      have h := Order.shift_le hN
      rw [shift_succ''] at h
      exact h.wk.wk
    have hJFs : Δ ⊢[PRAAx] pmul (Syn.shift p) (Syn.shift N) (fullWord (Syn.shift p) (Syn.shift u) (Syn.shift W))
        (fullWord (Syn.shift p) (Syn.shift g) (monus (Syn.shift p) (succ zero))) ≐
        fullWord (Syn.shift p) (monus (Syn.shift p) (succ zero)) (monus (Syn.shift p) (succ zero)) := by
      have h := Order.shift_eq hJF
      simp only [shf_pmul, shf_fullWord, sh_monus, shift_succ'', shf_zero] at h
      exact h.wk.wk
    -- The row `a = i + 1` lies in `[1, p − 1]`.
    have hsm : Δ ⊢[PRAAx] Syn.shift (monus p (succ zero)) ≐ monus (Syn.shift p) (succ zero) := by
      rw [sh_monus, shift_succ'', shf_zero]
      exact .eqRefl _
    have hv : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift p) (succ zero)) := lt_congr (.eqRefl _) hsm Prf.hyp0
    have es := eq_add_of_le hps
    have has : Δ ⊢[PRAAx] lt (succ (var 0)) (Syn.shift p) := by
      show Δ ⊢[PRAAx] le (succ (succ (var 0))) (Syn.shift p)
      ipra_le sl hv with natEq es
    have ha1 : Δ ⊢[PRAAx] le (succ zero) (succ (var 0)) := Order.succ_le_succ (zero_le _)
    have row : Δ ⊢[PRAAx] le (succ zero)
        (inst2 linB (succ (var 0)) (Syn.shift (pairT p (pairT g (monus p (succ zero))))) +
          inst2 linB (succ (var 0)) (Syn.shift (pairT p (pairT u W)))) := by
      rw [eXg, eXJ]
      exact row_cover_inst hp2s hprs hg1s hWs hugs hNs hJFs ha1 has
    exact le_congr (.eqRefl _) (congrAdd (sum_succ' linB _ _) (sum_succ' linB _ _)).eqSymm (step_add ih row)
  have h := qfIndAtMost (P := P) (le_refl (monus p (succ zero))) hP base step
  simp only [P, subst_le, PTm.subst_add, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  have e₁ := eq_add_of_le hp
  have hps : Γ ⊢[PRAAx] p ≐ succ (monus p (succ zero)) := by ipra_lc natEq e₁
  exact le_congr (.eqRefl _) (congrAdd (congrAp2 (sumF linB) hps.eqSymm (.eqRefl _))
    (congrAp2 (sumF linB) hps.eqSymm (.eqRefl _))) h

/-- In degree `0` no `X + a` divides: the packet's divisibility bit needs `1 ≤ d`. -/
theorem bit_deg_zero {p a u W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) (hu : Γ ⊢[PRAAx] u ≐ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a u W) ≐ zero := by
  refine .orE (bit_cases (divides_le_one _ _ _ _ _)) Prf.hyp0 ?_
  have hd : ((app PacketPolynomial.divides (five p (succ zero) a u W) ≐ succ zero) :: Γ) ⊢[PRAAx]
      le (succ zero) u := Prf.andE₁ (word_of_divides hp2.wk (lin_lt ha.wk) hW.wk Prf.hyp0)
  exact lt_zero_absurd _ (le_congr (.eqRefl _) hu.wk hd)

theorem count_zero_deg {p u W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hu : Γ ⊢[PRAAx] u ≐ zero)
    (hW : Γ ⊢[PRAAx] lt W (pw p u)) : Γ ⊢[PRAAx] rootCount p u W ≐ zero := by
  refine sum_zero_of_bounded linB (pairT p (pairT u W)) p (.allI (.impI ?_))
  simp only [shift_pairT]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift p) :: Γ.map Fm.shift
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
  have has : Δ ⊢[PRAAx] lt (var 0) (Syn.shift p) := Prf.hyp0
  have hWs : Δ ⊢[PRAAx] lt (Syn.shift W) (pw (Syn.shift p) (Syn.shift u)) := by
    have h := Order.shift_lt hW
    rw [shf_pw] at h
    exact h.wk
  have hus : Δ ⊢[PRAAx] Syn.shift u ≐ zero := by
    have h := Order.shift_eq hu
    rw [shf_zero] at h
    exact h.wk
  exact (lin_term _ _ _ _).eqTrans (bit_deg_zero hp2s has hWs hus)

/-- `S(u, W) ≤ u` for every monic `(u, W)`, including degree `0`. -/
theorem count_le_deg {p u W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) (hW : Γ ⊢[PRAAx] lt W (pw p u)) :
    Γ ⊢[PRAAx] le (rootCount p u W) u := by
  refine .orE (lt_or_le zero u) ?_ ?_
  · have hu : (lt zero u :: Γ) ⊢[PRAAx] le (succ zero) u := Prf.hyp0
    exact le_congr (first_layer_count p u W hu) (.eqRefl _) (factor_budget hp2.wk hpc.wk hW.wk)
  · have hu : (le u zero :: Γ) ⊢[PRAAx] u ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact le_congr (count_zero_deg hp2.wk hu hW.wk).eqSymm (.eqRefl _) (zero_le u)

theorem lower_of_cover {n S T u g : PTm k} (hlow : Γ ⊢[PRAAx] le n (S + T)) (hT : Γ ⊢[PRAAx] le T u)
    (hn : Γ ⊢[PRAAx] n ≐ u + g) : Γ ⊢[PRAAx] le g S := by
  ipra_le sl hlow + sl hT with natEq hn

/-- `S(g, p ∸ 1) ≥ g` for `g ∣ p − 1`, `g ≥ 1`. -/
theorem count_gcd_lower {p g t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) (hpr : Γ ⊢[PRAAx] Primes.prime p)
    (hg1 : Γ ⊢[PRAAx] le (succ zero) g) (hgt : Γ ⊢[PRAAx] monus p (succ zero) ≐ g * t)
    (hgp : Γ ⊢[PRAAx] le g (monus p (succ zero))) :
    Γ ⊢[PRAAx] le g (rootCount p g (monus p (succ zero))) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hN : Γ ⊢[PRAAx] le (succ p) (succ p) := le_refl _
  have hJF := cyc_cofactor hp2 hg1 hgt hgp hN
  have hug : Γ ⊢[PRAAx] monus p (succ zero) ≐ cycU p g + g := (eq_add_of_le hgp).eqTrans (add_comm _ _)
  have hW : Γ ⊢[PRAAx] lt (cycW p (succ p) g) (pw p (cycU p g)) := rem_pw_lt hp
  exact lower_of_cover (count_pair_lower hp2 hpr hg1 hW hug hN hJF) (count_le_deg hp2 hpc hW) hug

/-! ## The first-layer exponent -/

/-- For `p` passing the prime test, `p ≥ 2` and `m ≥ 1`:
`factorSum(p, 1, m, p ∸ 1) = gcd(m, p − 1)`. -/
theorem first_layer_gcd {p m : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p (succ zero) m (monus p (succ zero))) ≐
      gcd m (monus p (succ zero)) := by
  have hpr : Γ ⊢[PRAAx] Primes.prime p := prime_of_test hpc
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hpm1 : Γ ⊢[PRAAx] le (succ zero) (monus p (succ zero)) := Common.one_le_monus_of_lt (succ zero) p hp2
  -- `g = gcd(m, p − 1)` is positive and divides `m` and `p − 1`.
  have hg : Γ ⊢[PRAAx] gcd m (monus p (succ zero)) ≐ succ (pred (gcd m (monus p (succ zero)))) :=
    Foundations.ChineseRemainder.gcd_pos (Common.pos_of_one_le hm)
  have hg1 : Γ ⊢[PRAAx] le (succ zero) (gcd m (monus p (succ zero))) := Common.one_le_of_pos hg
  have hd := gcd_dvd_at hg
  have hgm := DiophantineNumberTheory.Coprime.eq_of_dvd' hg (Prf.andE₁ hd)
  have hgt := DiophantineNumberTheory.Coprime.eq_of_dvd' hg (Prf.andE₂ hd)
  have hgp : Γ ⊢[PRAAx] le (gcd m (monus p (succ zero))) (monus p (succ zero)) :=
    DiophantineNumberTheory.Coprime.dvd_le' hg (Prf.andE₂ hd) (Common.pos_of_one_le hpm1)
  have hgw : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p (gcd m (monus p (succ zero)))) :=
    lt_of_lt_of_le (pred_word_lt hp) (le_base_pw hg1)
  -- `S(m) = S(g)`, `S(g) ≤ g` and `S(g) ≥ g`.
  have h2 := count_eq_gcd hp2 hpr hm hg1 hgm (bezout_at m (monus p (succ zero)))
  have hup : Γ ⊢[PRAAx] le (rootCount p (gcd m (monus p (succ zero))) (monus p (succ zero)))
      (gcd m (monus p (succ zero))) :=
    le_congr (first_layer_count p (gcd m (monus p (succ zero))) (monus p (succ zero)) hg1) (.eqRefl _)
      (factor_budget hp2 hpc hgw)
  have hlow := count_gcd_lower hp2 hpc hpr hg1 hgt hgp
  exact (first_layer_count p m (monus p (succ zero)) hm).eqTrans (h2.eqTrans (le_antisymm hup hlow))

/-- The packet form: `rootDegree(m, 0, 0, 1, p, 1) = gcd(m, p − 1)`. -/
theorem root_degree_one {p m : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six m zero zero (succ zero) p (succ zero)) ≐
      gcd m (monus p (succ zero)) := by
  have h11 : Γ ⊢[PRAAx] le (succ zero) (succ zero : PTm k) := le_refl _
  have hz : Γ ⊢[PRAAx] zeroBit (succ zero : PTm k) ≐ zero :=
    (congrMul (leBit_of_lt h11) (.eqRefl _)).eqTrans (zero_mul _)
  refine (readRootDegree m p (succ zero)).eqTrans ((ite_of_succ (leBit_of_le hp2)).eqTrans
    ((ite_of_zero hz).eqTrans ?_))
  exact (four_congr PacketPolynomial.factorSum (.eqRefl _) (.eqRefl _) (.eqRefl _) (residue_eq m p hm hp2)).eqTrans
    (first_layer_gcd hpc hp2 hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
