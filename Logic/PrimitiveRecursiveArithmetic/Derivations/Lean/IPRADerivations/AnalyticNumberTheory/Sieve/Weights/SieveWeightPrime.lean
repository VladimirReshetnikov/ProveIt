import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightValues

/-!
# The vector of the explicit sieve weights at `k p` for a prime `p`

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, `eq:weight-formula`:
"Since the indices in `eq:explicit-sieve-weights` are squarefree, writing `r = ds` yields
`λ_d = μ(d) d / (φ(d) G) · G_{dq}(z/d)`".

The paper uses `φ(ds) = φ(d) φ(s)` and `μ(ds) = μ(d) μ(s)` for squarefree `ds`. Here the same information is
derived one prime at a time, for the parts `Y^±_r = [gcd(r, q) = 1] [r ≥ 1] μ^±(r) z!/φ(r)` of the cleared vector
(`SieveWeightValues`), a prime `p` and `k ≥ 1`:

* `Y_kill`: `Y^±_{kp} = 0` when `p ∣ k` (`kp` is not squarefree; `Mobius.kill`);
* `Y_step`: `(p − 1) Y⁺_{kp} ≤ Y⁻_k` and `(p − 1) Y⁻_{kp} ≤ Y⁺_k` when `p ∤ k`, `kp ≤ z` and `q ≥ 1`
  (`Mobius.swap` with `MobiusBounds.mu_bound`, `φ(kp) = φ(k)(p − 1)` by `Multiplicative.phi_mul_at` and
  `Radical.phi_prime`, and the exact divisions `z! = φ(r) · (z!/φ(r))`);
* `abs_step`: `(p − 1) (Y⁺_{kp} + Y⁻_{kp}) ≤ Y⁺_k + Y⁻_k`, i.e. `(p − 1) |Y_{kp}| ≤ |Y_k|`.

With equality in place of `≤` these say `|Y_{kp}| = |Y_k| / (p − 1)` when `kp` is coprime to `q`; only the
inequality is needed for the weight bound.

* `val_pos`, `val_zero'`: `v_p(a) ≥ 1` when `p ∣ a`, and `v_p(a) = 0` when `p ∤ a`, for `a ≥ 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightPrime

open_ipra exports
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN prime_two swap kill congrSg zero_mul_l)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (mul_cancel)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightFacts (g_supp)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightValues (YP YN YP_at YN_at)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Valuation and divisibility -/

/-- `v_p(a) ≥ 1` when `p ∣ a`, for `p ≥ 2` and `a ≥ 1`. -/
theorem val_pos {p a : PTm n} (hp2 : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hd : Γ ⊢[PRAAx] rem a p ≐ zero) : Γ ⊢[PRAAx] le one (val p a) :=
  Order.zero_lt_of_eq_succ (Valuation.val_eq_succ_pred_of_dvd hp2 ha hd)

/-- `v_p(a) = 0` when `p ∤ a`, for `p ≥ 2` and `a ≥ 1`. -/
theorem val_zero' {p a : PTm n} (hp2 : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hna : Γ ⊢[PRAAx] neg (dvd p a)) : Γ ⊢[PRAAx] val p a ≐ zero :=
  ValuationMul.val_zero_of_not_dvd hp2 ha hna

/-! ## Order facts for `k p` -/

/-- `p ≤ k p` for `k ≥ 1`. -/
theorem p_le_mul {k : PTm n} (p : PTm n) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) : Γ ⊢[PRAAx] le p (k * p) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right p (Common.one_le_of_pos hk))

/-- `k ≤ k p` for `p ≥ 1`. -/
theorem k_le_mul {p : PTm n} (k : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) : Γ ⊢[PRAAx] le k (k * p) :=
  le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left k (Common.one_le_of_pos hp))

/-! ## The case `p ∣ k` -/

theorem yz {g s m w : PTm n} (h : Γ ⊢[PRAAx] m ≐ zero) : Γ ⊢[PRAAx] g * ((s * m) * w) ≐ zero := by
  ipra_lc 𝔞 g * 𝔞 s * 𝔞 w * natEq h

/-- `Y^±_{kp} = 0` when `p ∣ k`. -/
theorem Y_kill {p k : PTm n} (P : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (hd : Γ ⊢[PRAAx] rem k p ≐ zero) :
    Γ ⊢[PRAAx] (inst2 YP (k * p) P ≐ zero) ⋏ (inst2 YN (k * p) P ≐ zero) := by
  have hp2 := prime_two hp
  have hpN : Γ ⊢[PRAAx] lt p (succ (k * p)) := Order.succ_le_succ (p_le_mul p hk)
  have kl := kill (N := succ (k * p)) hp hpN hk (val_pos hp2 hk hd)
  rw [YP_at, YN_at]
  exact .andI (yz (Prf.andE₁ kl)) (yz (Prf.andE₂ kl))

/-! ## The case `p ∤ k` -/

/-- `(p − 1) · (z!/φ(kp)) = z!/φ(k)` from the exact divisions and `φ(kp) = φ(k)(p − 1)`. -/
theorem w_alg {B φk φkp pm wk wkp : PTm n} (b1 : Γ ⊢[PRAAx] B ≐ φkp * wkp) (b2 : Γ ⊢[PRAAx] B ≐ φk * wk)
    (eφ : Γ ⊢[PRAAx] φkp ≐ φk * pm) : Γ ⊢[PRAAx] φk * (pm * wkp) ≐ φk * wk := by
  ipra_lc natEq b2 - natEq b1 - 𝔞 wkp * natEq eφ

theorem mid_alg {pm m w1 w2 : PTm n} (hw : Γ ⊢[PRAAx] pm * w1 ≐ w2) :
    Γ ⊢[PRAAx] pm * (one * ((one * m) * w1)) ≐ one * ((one * m) * w2) := by
  ipra_lc 𝔞 m * natEq hw

/-- The step for one part: `(p − 1) · [gcd(kp, q) = 1] [kp ≥ 1] m₁ z!/φ(kp) ≤ [gcd(k, q) = 1] [k ≥ 1] m₂ z!/φ(k)`
when `m₁ = m₂`. -/
theorem step_gen {p k P m1 m2 : PTm n} (hq : Γ ⊢[PRAAx] le one (fstT P)) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hna : Γ ⊢[PRAAx] neg (dvd p k))
    (hz : Γ ⊢[PRAAx] le (k * p) (sndT (sndT P))) (hm : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] le
      (monus p one * (eqb (gcd (k * p) (fstT P)) one *
        ((sg (k * p) * m1) * quo (fact (sndT (sndT P))) (phi (k * p)))))
      (eqb (gcd k (fstT P)) one * ((sg k * m2) * quo (fact (sndT (sndT P))) (phi k))) := by
  have hp1 := p_pos (prime_two hp)
  have hkp : Γ ⊢[PRAAx] k * p ≐ succ (pred (k * p)) := Combinatorics.LegendreDigits.pos_mul' hk hp1
  have hg : Γ ⊢[PRAAx] gcd k p ≐ one := gcd_comm_one hk (gcd_prime hp hna)
  have eφ : Γ ⊢[PRAAx] phi (k * p) ≐ phi k * monus p one :=
    (phi_mul_at hk hp1 hg).eqTrans (congrMul (.eqRefl _) (phi_prime hp))
  have b1 := phi_quo hkp hz
  have b2 := phi_quo hk (le_trans (k_le_mul k hp1) hz)
  have hw : Γ ⊢[PRAAx] monus p one * quo (fact (sndT (sndT P))) (phi (k * p)) ≐
      quo (fact (sndT (sndT P))) (phi k) := mul_cancel (Order.phi_pos hk) (w_alg b1 b2 eφ)
  let productBit := eqb (gcd (k * p) (fstT P)) one
  let factorBit := eqb (gcd k (fstT P)) one
  let F := fact (sndT (sndT P))
  have divides := eqb_of_eq (dvd_of_eq' hk (w := p) (.eqRefl (k * p)))
  have support : Γ ⊢[PRAAx] factorBit * productBit ≐ productBit := by
    ipra_lc [factorBit, productBit] natEq (g_supp (r := k * p) hq hk) -
      𝔞 factorBit * 𝔞 productBit * natEq divides + 𝔞 productBit * natEq divides
  have bits := le_congr support (Common.mul_one_right _)
    (mul_le_mul_left factorBit (Common.eqb_le_one (gcd (k * p) (fstT P)) one))
  refine le_congr ?_ ?_ (mul_le_mul_right (m2 * quo F (phi k)) bits)
  · refine (congrMul (.eqRefl _) (congrMul hm.eqSymm hw.eqSymm)).eqTrans ?_
    ipra_lc [productBit, F]
      -𝔞 productBit * 𝔞 (monus p one) * 𝔞 m1 * 𝔞 (quo F (phi (k * p))) * natEq (sg_pos hkp)
  · exact congrMul (.eqRefl _)
      (congrMul ((one_mul _).eqSymm.eqTrans (congrMul (sg_pos hk).eqSymm (.eqRefl _))) (.eqRefl _))

/-- `(p − 1) Y⁺_{kp} ≤ Y⁻_k` and `(p − 1) Y⁻_{kp} ≤ Y⁺_k` for a prime `p ∤ k`, `k ≥ 1`, `kp ≤ z`, `q ≥ 1`. -/
theorem Y_step {p k P : PTm n} (hq : Γ ⊢[PRAAx] le one (fstT P)) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hna : Γ ⊢[PRAAx] neg (dvd p k))
    (hz : Γ ⊢[PRAAx] le (k * p) (sndT (sndT P))) :
    Γ ⊢[PRAAx] le (monus p one * inst2 YP (k * p) P) (inst2 YN k P) ⋏
      le (monus p one * inst2 YN (k * p) P) (inst2 YP k P) := by
  have hp2 := prime_two hp
  have hp1 := p_pos hp2
  have hpN : Γ ⊢[PRAAx] lt p (succ (k * p)) := Order.succ_le_succ (p_le_mul p hk)
  have sw := swap (N := succ (k * p)) hp hpN hk (val_zero' hp2 hk hna)
  have mb := mu_bound (N := succ (k * p)) hk (Order.succ_le_succ (k_le_mul k hp1))
  rw [YP_at, YN_at, YP_at, YN_at]
  exact .andI (step_gen hq hp hk hna hz ((Prf.andE₁ sw).eqTrans (Prf.andE₂ mb)))
    (step_gen hq hp hk hna hz ((Prf.andE₂ sw).eqTrans (Prf.andE₁ mb)))

theorem add_step {pm a b c d : PTm n} (h1 : Γ ⊢[PRAAx] le (pm * a) d) (h2 : Γ ⊢[PRAAx] le (pm * b) c) :
    Γ ⊢[PRAAx] le (pm * (a + b)) (c + d) := by
  ipra_le sl h1 + sl h2

/-- `(p − 1) (Y⁺_{kp} + Y⁻_{kp}) ≤ Y⁺_k + Y⁻_k`. -/
theorem abs_step {p k P : PTm n} (hq : Γ ⊢[PRAAx] le one (fstT P)) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hna : Γ ⊢[PRAAx] neg (dvd p k))
    (hz : Γ ⊢[PRAAx] le (k * p) (sndT (sndT P))) :
    Γ ⊢[PRAAx] le (monus p one * (inst2 YP (k * p) P + inst2 YN (k * p) P)) (inst2 YP k P + inst2 YN k P) := by
  have s := Y_step hq hp hk hna hz
  exact add_step (Prf.andE₁ s) (Prf.andE₂ s)

end LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightPrime
