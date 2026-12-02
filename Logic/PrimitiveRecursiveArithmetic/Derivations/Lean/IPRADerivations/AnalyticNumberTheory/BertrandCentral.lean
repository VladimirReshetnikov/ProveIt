import IPRADerivations.Combinatorics.CentralBinomial
import IPRADerivations.DiophantineNumberTheory.ResidueFacts

/-!
# Bertrand's postulate: the odd central binomial coefficient

Packet: `analytic-number-theory/bertrand_ipra`, `bertrand.tex`, §"Two estimates from Pascal's triangle", the
estimate (5): `C(2a + 1, a) ≤ 4^a`.

The two equal middle terms of the odd binomial row are bounded by the row sum `2^{2a+1}`:

* `cb_succ_odd`: `C(2k + 2, k + 1) = 2 C(2k + 1, k)`, from `(k + 1) C(2k + 2, k + 1) = 2 (2k + 1) C(2k, k)`
  and the two Catalan identities `(k + 1) Cat_k = C(2k, k)`, `(2k + 1) Cat_k = C(2k + 1, k)`;
* `cb_succ_le`: `C(2k + 2, k + 1) ≤ 4 C(2k, k)`, from `2 Cat_k + C(2k + 2, k + 1) = 4 C(2k, k)`;
* `cb_succ_half`: `C(2k + 2, k + 1) ≤ 2 · 4^k`, by bounding the two middle terms of the odd row;
* `odd_binom_le` (the estimate (5)): `C(2k + 1, k) ≤ 4^k`;
* `odd_binom_pos`: `C(2k + 1, k) ≥ 1`.

Powers of four are written `2^{2k}`, as in `CentralBinomial.central_lower`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BertrandCentral

open_ipra exports
open LeanProofs.IPRA.Combinatorics.Binomial
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel bBody inst2_b binom_sum_open)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw congrBinom)
open LeanProofs.IPRA.Combinatorics.Catalan (cb cat cb_rec cb_zero cat_spec cat_odd_binom cat_telescope succ_pos)
open LeanProofs.IPRA.Combinatorics.CentralBinomial (central_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueFacts (pw_two)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The central coefficient of the next even row -/

/-- `C(2k + 2, k + 1) = 2 C(2k + 1, k)`. -/
theorem cb_succ_odd (k : PTm n) : Γ ⊢[PRAAx] cb (succ k) ≐ two * binom (succ (two * k)) k := by
  refine mul_cancel (D := succ k) (succ_pos k) ?_
  ipra_lc natEq (cb_rec k) - 2 * (2 * 𝔞(k) + 1) * natEq (cat_spec k) + 2 * (𝔞(k) + 1) * natEq (cat_odd_binom k)

/-- `C(2k + 2, k + 1) ≤ 4 C(2k, k)`. -/
theorem cb_succ_le (k : PTm n) : Γ ⊢[PRAAx] le (cb (succ k)) ((two * two) * cb k) :=
  le_of_eq_add (d := two * cat k) ((cat_telescope k).eqSymm.eqTrans (add_comm _ _))

/-- `C(2, 1) = 2`. -/
theorem cb_one : Γ ⊢[PRAAx] cb (succ (zero : PTm n)) ≐ two := by
  ipra_lc natEq (cb_rec zero) + 2 * natEq (cb_zero)

/-- `4^{k+1} = 4 · 4^k`, as `2^{2(k+1)} = 4 · 2^{2k}`. -/
theorem four_step (k : PTm n) : Γ ⊢[PRAAx] pw two (two * succ k) ≐ (two * two) * pw two (two * k) := by
  have e : Γ ⊢[PRAAx] two * succ k ≐ two * k + two := by ipra_ring
  exact (congrPw (.eqRefl _) e).eqTrans ((pw_add two (two * k) two).eqTrans
    ((congrMul (.eqRefl _) (pw_two two)).eqTrans (mul_comm _ _)))

/-- `4^0 = 1`. -/
theorem four_zero : Γ ⊢[PRAAx] pw two (two * (zero : PTm n)) ≐ one := by
  have e : Γ ⊢[PRAAx] two * (zero : PTm n) ≐ zero := by ipra_ring
  exact (congrPw (.eqRefl _) e).eqTrans (pw_zero two)

/-- `C(2k + 2, k + 1) ≤ 2 · 4^k`. -/
theorem cb_succ_half (k : PTm n) : Γ ⊢[PRAAx] le (cb (succ k)) (two * pw two (two * k)) := by
  let row := succ (two * k)
  have hk : Γ ⊢[PRAAx] le k (two * k) := le_of_eq_add (d := k) (by ipra_ring)
  have hj := Order.succ_le_succ hk
  have hc : Γ ⊢[PRAAx] monus (succ (two * k)) k ≐ succ k := Common.monus_of_eq (by ipra_ring)
  have hs := (congrBinom (.eqRefl row) hc.eqSymm).eqTrans (Combinatorics.BellTriangle.binom_symm (le_of_lt hj))
  have h₁ := term_le_sum (Γ := Γ) bBody (x := row) (le_refl (succ k))
  have h₂ := sum_succ' (Γ := Γ) bBody (succ k) row
  rw [inst2_b] at h₁ h₂
  have middle : Γ ⊢[PRAAx] binom row k + binom row (succ k) ≐ cb (succ k) := by
    ipra_lc natEq hs - natEq (cb_succ_odd (Γ := Γ) k)
  have shortBound := le_congr middle h₂.eqSymm (add_le_add₂ h₁ (le_refl _))
  have tail := SumReindex.sum_le_bound bBody (x := row) (Order.succ_le_succ hj)
  have total : Γ ⊢[PRAAx] ap2 (sumF bBody) (succ row) row ≐ pw two row := by
    simpa using inst (Γ := Γ) binom_sum_open ![row]
  exact le_congr (.eqRefl _) (total.eqTrans ((pw_succ _ _).eqTrans (mul_comm _ _))) (le_trans shortBound tail)

/-! ## The estimate (5) -/

/-- `C(2k + 1, k) ≤ 4^k`. -/
theorem odd_binom_le (k : PTm n) : Γ ⊢[PRAAx] le (binom (succ (two * k)) k) (pw two (two * k)) :=
  mul_le_cancel (d' := one) (le_congr (cb_succ_odd k) (.eqRefl _) (cb_succ_half k))

/-- `C(2k + 1, k) ≥ 1`. -/
theorem odd_binom_pos (k : PTm n) :
    Γ ⊢[PRAAx] binom (succ (two * k)) k ≐ succ (pred (binom (succ (two * k)) k)) :=
  DiophantineNumberTheory.Coprime.pos_of_eq_mul (Common.pos_of_one_le (central_pos (succ k))) (cb_succ_odd k)

end LeanProofs.IPRA.AnalyticNumberTheory.BertrandCentral
