import IPRADerivations.DiophantineNumberTheory.GcdList
import IPRADerivations.Foundations.BoundedReflection

/-!
# Divisors of a coprime product (`robin_ipra_research_2026-11-19`, multiplicativity of `σ`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/lcm_bridge.tex`, Lemma "Exact finite identity":
"The finite geometric-series formula and multiplicativity of `σ` give `A(L_P) = Π_{p≤P} (1 − p^{−a_p(P)−1})/(1 − p^{−1})`",
and `report.tex`, `thm:three` (products of at most three prime powers). Multiplicativity of `σ` rests on the
factorization of the divisors of a coprime product, proved here for `m, N ≥ 1` with `gcd(m, N) = 1`:

* `split_exists`: a divisor `d ≥ 1` of `mN` is `d = a b` with `a = gcd(d, m) ∣ m` and `b = d / a ∣ N`
  (`Coprime.coprime_quotients` and Gauss's lemma `Coprime.gauss`);
* `split_unique`: `a b = a' b'` with `a, a' ∣ m`, `b, b' ∣ N` forces `a = a'` and `b = b'`;
* `cnt_pt`: the pointwise count `[a ∣ m][b ∣ N][ab = d] = [d ∣ mN][a = a₀][b = b₀]` for `d ≥ 1`, with
  `a₀ = gcd(d, m)`, `b₀ = d / a₀`: each divisor of `mN` has exactly one factorization, and other `d` have none.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_le' gcd_dvd' gauss coprime_dvd_left
  gcd_comm_one coprime_quotients pos_of_eq_mul one_le_of_pos dvd_mul')

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Cancellation and positivity -/

alias mul_cancel := LeanProofs.IPRA.Common.mul_cancel_eq

/-- A divisor of a positive number is positive. -/
theorem pos_of_dvd {a m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (h : Γ ⊢[PRAAx] dvd a m) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) := by
  refine .orE (zero_or_succ a) ?_ Prf.hyp0
  have z : ((a ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero :=
    (rem_by_zero m).eqSymm.eqTrans ((congrAp2 remF (.eqRefl _) Prf.hyp0).eqSymm.eqTrans h.wk)
  exact succ_ne_zero' _ (hm.wk.eqSymm.eqTrans z)

/-! ## Existence and uniqueness of the factorization -/

/-- A divisor `d ≥ 1` of `mN` is `gcd(d, m) · (d / gcd(d, m))` with the factors dividing `m` and `N`. -/
theorem split_exists {d m N : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
    (h : Γ ⊢[PRAAx] dvd d (m * N)) :
    (Γ ⊢[PRAAx] dvd (gcd d m) m) ∧ (Γ ⊢[PRAAx] dvd (quo d (gcd d m)) N) ∧
      (Γ ⊢[PRAAx] d ≐ gcd d m * quo d (gcd d m)) := by
  have hu := gcd_pos (B := m) hd
  have hud := gcd_dvd' (b := m) hd
  have eD := eq_of_dvd' hu (Prf.andE₁ hud)
  have eM := eq_of_dvd' hu (Prf.andE₂ hud)
  have cq := coprime_quotients (c := m) hd
  have hk := eq_of_dvd' hd h
  have he := pos_of_eq_mul hd eD
  have c1 : Γ ⊢[PRAAx] gcd d m * (quo m (gcd d m) * N) ≐ gcd d m * (quo d (gcd d m) * quo (m * N) d) := by
    refine withEq eM fun h1 => withEq eD fun h2 => withEq hk fun h3 => ?_
    ipra_lc h3 - 𝔞 N * h1 + 𝔞 (quo (m * N) d) * h2
  have c2 := mul_cancel hu c1
  have hdv : Γ ⊢[PRAAx] dvd (quo d (gcd d m)) (quo m (gcd d m) * N) := dvd_of_eq' he c2
  exact ⟨Prf.andE₂ hud, gauss he cq hdv, eD⟩

/-- `a b = a' b'` with `a, a' ∣ m`, `b, b' ∣ N` and `gcd(m, N) = 1` forces `a = a'`, `b = b'`. -/
theorem split_unique {a b a' b' m N : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one) (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N)
    (ha' : Γ ⊢[PRAAx] dvd a' m) (hb' : Γ ⊢[PRAAx] dvd b' N) (h : Γ ⊢[PRAAx] a * b ≐ a' * b') :
    (Γ ⊢[PRAAx] a ≐ a') ∧ (Γ ⊢[PRAAx] b ≐ b') := by
  have pa := pos_of_dvd hm ha
  have pa' := pos_of_dvd hm ha'
  have pb := pos_of_dvd hN hb
  have pb' := pos_of_dvd hN hb'
  -- `gcd(a, b') = 1` and `gcd(a', b) = 1`
  have g1 : Γ ⊢[PRAAx] gcd a N ≐ one := coprime_dvd_left pa ha hc
  have g1' : Γ ⊢[PRAAx] gcd a' N ≐ one := coprime_dvd_left pa' ha' hc
  have g2 : Γ ⊢[PRAAx] gcd a b' ≐ one := gcd_comm_one pa (coprime_dvd_left pb' hb' (gcd_comm_one hN g1))
  have g2' : Γ ⊢[PRAAx] gcd a' b ≐ one := gcd_comm_one pa' (coprime_dvd_left pb hb (gcd_comm_one hN g1'))
  -- `a ∣ a'` and `a' ∣ a`
  have d1 : Γ ⊢[PRAAx] dvd a (b' * a') :=
    dvd_of_eq' pa (w := b) (((mul_comm _ _).eqTrans h.eqSymm))
  have d2 : Γ ⊢[PRAAx] dvd a' (b * a) :=
    dvd_of_eq' pa' (w := b') (((mul_comm _ _).eqTrans h))
  have aa : Γ ⊢[PRAAx] dvd a a' := gauss pa g2 d1
  have aa' : Γ ⊢[PRAAx] dvd a' a := gauss pa' g2' d2
  have e : Γ ⊢[PRAAx] a ≐ a' := le_antisymm (dvd_le' pa aa pa') (dvd_le' pa' aa' pa)
  exact ⟨e, mul_cancel pa (h.eqTrans (congrMul e.eqSymm (.eqRefl _)))⟩

/-! ## The pointwise count -/

/-- Three indicators: either their product vanishes or all three are `1`. -/
theorem tri {x y z : PTm n} (hx : Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ one)) (hy : Γ ⊢[PRAAx] (y ≐ zero) ⋎ (y ≐ one))
    (hz : Γ ⊢[PRAAx] (z ≐ zero) ⋎ (z ≐ one)) :
    Γ ⊢[PRAAx] (x * y * z ≐ zero) ⋎ ((x ≐ one) ⋏ ((y ≐ one) ⋏ (z ≐ one))) := by
  refine .orE hx ?_ ?_
  · exact .orI₁ (withEq Prf.hyp0 fun e => by apply deriveNat; ipra_simps; rw [e]; ring)
  refine .orE hy.wk ?_ ?_
  · exact .orI₁ (withEq Prf.hyp0 fun e => by apply deriveNat; ipra_simps; rw [e]; ring)
  refine .orE hz.wk.wk ?_ ?_
  · exact .orI₁ (withEq Prf.hyp0 fun e => by apply deriveNat; ipra_simps; rw [e]; ring)
  exact .orI₂ (.andI Prf.hyp1.wk (.andI Prf.hyp1 Prf.hyp0))

/-- All three tests pass for `(a, b)`: `d ∣ mN`. -/
theorem pass_dvd {d m N a b : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (ha : Γ ⊢[PRAAx] dvd a m) (hb : Γ ⊢[PRAAx] dvd b N)
    (hab : Γ ⊢[PRAAx] a * b ≐ d) : Γ ⊢[PRAAx] dvd d (m * N) := by
  have em := eq_of_dvd' (pos_of_dvd hm ha) ha
  have eN := eq_of_dvd' (pos_of_dvd hN hb) hb
  refine dvd_of_eq' hd (w := quo m a * quo N b) ?_
  refine withEq em fun h1 => withEq eN fun h2 => withEq hab fun h3 => ?_
  ipra_lc 𝔞 N * h1 + 𝔞 a * 𝔞 (quo m a) * h2 + 𝔞 (quo m a) * 𝔞 (quo N b) * h3

private abbrev all_one (a b c : PTm n) : Fm PTm n :=
  (a ≐ one) ⋏ ((b ≐ one) ⋏ (c ≐ one))

private theorem product_one {a b c : PTm n} (h : Γ ⊢[PRAAx] all_one a b c) :
    Γ ⊢[PRAAx] a * b * c ≐ one :=
  (congrMul ((congrMul h.andE₁ h.andE₂.andE₁).eqTrans (one_mul _)) h.andE₂.andE₂).eqTrans (one_mul _)

/-- Products of three indicators agree when the passing tests are equivalent. -/
private theorem tri_congr {a b c x y z : PTm n}
    (lhs : Γ ⊢[PRAAx] (a * b * c ≐ zero) ⋎ all_one a b c)
    (rhs : Γ ⊢[PRAAx] (x * y * z ≐ zero) ⋎ all_one x y z)
    (forward : Γ ⊢[PRAAx] all_one a b c ⟶ all_one x y z)
    (backward : Γ ⊢[PRAAx] all_one x y z ⟶ all_one a b c) :
    Γ ⊢[PRAAx] a * b * c ≐ x * y * z := by
  refine .orE lhs ?_ ?_
  · refine .orE rhs.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm) ?_
    exact succ_ne_zero' _ ((product_one (.impE backward.wk.wk Prf.hyp0)).eqSymm.eqTrans Prf.hyp1)
  · exact (product_one Prf.hyp0).eqTrans (product_one (.impE forward.wk Prf.hyp0)).eqSymm

/-- `[a ∣ m][b ∣ N][ab = d] = [d ∣ mN][a = gcd(d,m)][b = d/gcd(d,m)]` for `d, m, N ≥ 1`, `gcd(m, N) = 1`. -/
theorem cnt_pt {d m N : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hc : Γ ⊢[PRAAx] gcd m N ≐ one) (a b : PTm n) :
    Γ ⊢[PRAAx] eqb (rem m a) zero * eqb (rem N b) zero * eqb (a * b) d ≐
      eqb (rem (m * N) d) zero * (eqb a (gcd d m) * eqb b (quo d (gcd d m))) := by
  let lhs := all_one (eqb (rem m a) zero) (eqb (rem N b) zero) (eqb (a * b) d)
  let rhs := all_one (eqb (rem (m * N) d) zero) (eqb a (gcd d m)) (eqb b (quo d (gcd d m)))
  have forward : Γ ⊢[PRAAx] lhs ⟶ rhs := by
    refine .impI ?_
    have h : (lhs :: Γ) ⊢[PRAAx] lhs := Prf.hyp0
    have ha := eq_of_eqb h.andE₁
    have hb := eq_of_eqb h.andE₂.andE₁
    have hab := eq_of_eqb h.andE₂.andE₂
    have divisor := pass_dvd hd.wk hm.wk hN.wk ha hb hab
    obtain ⟨ha₀, hb₀, split⟩ := split_exists hd.wk hc.wk divisor
    obtain ⟨ea, eb⟩ := split_unique hm.wk hN.wk hc.wk ha hb ha₀ hb₀ (hab.eqTrans split)
    exact .andI (eqb_of_eq divisor) (.andI (eqb_of_eq ea) (eqb_of_eq eb))
  have backward : Γ ⊢[PRAAx] rhs ⟶ lhs := by
    refine .impI ?_
    have h : (rhs :: Γ) ⊢[PRAAx] rhs := Prf.hyp0
    obtain ⟨ha₀, hb₀, split⟩ := split_exists hd.wk hc.wk (eq_of_eqb h.andE₁)
    have ea := eq_of_eqb h.andE₂.andE₁
    have eb := eq_of_eqb h.andE₂.andE₂
    exact .andI (eqb_of_eq (dvd_congr_left ea.eqSymm ha₀)) (.andI
      (eqb_of_eq (dvd_congr_left eb.eqSymm hb₀)) (eqb_of_eq ((congrMul ea eb).eqTrans split.eqSymm)))
  exact (tri_congr (tri (eqb_cases _ _) (eqb_cases _ _) (eqb_cases _ _))
    (tri (eqb_cases _ _) (eqb_cases _ _) (eqb_cases _ _)) forward backward).eqTrans (mul_assoc _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit

export_ipra AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
