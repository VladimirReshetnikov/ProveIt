import IPRADerivations.AnalyticNumberTheory.Zeta.ZetaPrecision

/-!
# The theta majorant sums to at most one (`zeta_functional_equation_ipra`)

Packet: `analytic-number-theory/zeta_functional_equation_ipra`, `finite_contract.md`: "The finite sum `psi_N`
satisfies `psi_N ≤ 1` and `|psi_N'| ≤ 1`. Indeed, `4n²2^{−3n²} ≤ 2^{−n}`, because `n² ≤ 4^{n−1}` and `n² ≥ n`.
Summing the last bound gives 1."

The majorant partial sums `Σ_{n=1}^{k} 4n² 2^{−3n²}` are kept over their common denominator `2^{3k²}`:
`S_k = Σ_{n<k} 4(n+1)² 2^{3k² − 3(n+1)²}`, computed by one recursion (`Sk`, `S_zero`, `S_succ`)

  `S_0 = 0`,  `S_{k+1} = 2^{6k+3} S_k + 4(k+1)²`   (as `3(k+1)² = 3k² + 6k + 3`).

* `theta_sum`: `2^k S_k + 2^{3k²} ≤ 2^{3k²} 2^k`, i.e. `Σ_{n=1}^{k} 4n² 2^{−3n²} ≤ 1 − 2^{−k}` — one QF induction
  whose step is `ZetaFiniteContract.theta_term` (`4n² 2^n ≤ 2^{3n²}`) at `n = k + 1`;
* `theta_sum_le_one`: `S_k ≤ 2^{3k²}`, i.e. the majorant sum is at most `1` for every `k`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ZetaThetaSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ZetaFiniteContract (theta_term)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The step over `0 = k`, `1 = S_k`: `2^{6k+3} S_k + 4(k+1)²`. -/
def stepS : PTm 3 := var 1 * pw two (num 6 * var 0 + num 3) + num 4 * (succ (var 0) * succ (var 0))

/-- `S_k = Σ_{n<k} 4(n+1)² 2^{3k² − 3(n+1)²}`. -/
def Sk (k : PTm n) : PTm n := ap2 (rec2 zero stepS) k zero

ipra_subst Sk

theorem S_zero : Γ ⊢[PRAAx] Sk (zero : PTm n) ≐ zero := by
  unfold Sk; simpa using rec2_zero (Γ := Γ) (zero : PTm 1) stepS (zero : PTm n)

theorem S_succ (k : PTm n) :
    Γ ⊢[PRAAx] Sk (succ k) ≐ Sk k * pw two (num 6 * k + num 3) + num 4 * (succ k * succ k) := by
  unfold Sk; simpa [stepS] using rec2_succ (Γ := Γ) (zero : PTm 1) stepS k (zero : PTm n)

/-- The invariant `2^k S_k + 2^{3k²} ≤ 2^{3k²} 2^k`. -/
def thInv (k : PTm n) : Fm PTm n :=
  le (pw two k * Sk k + pw two (num 3 * (k * k))) (pw two (num 3 * (k * k)) * pw two k)

ipra_subst thInv [subst_ap2]

/-- Rescale the previous sum and add the next term bounded by the halved geometric remainder. -/
private theorem cleared_geometric_step {P D S r a : PTm n}
    (previous : Γ ⊢[PRAAx] le (P * S + D) (D * P))
    (term : Γ ⊢[PRAAx] le (a * (P * two)) (D * r)) :
    Γ ⊢[PRAAx] le ((P * two) * (S * r + a) + D * r) ((D * r) * (P * two)) := by
  ipra_le 2 * 𝔞 r * sl previous + sl term

private theorem th_step {k : PTm n} (ih : Γ ⊢[PRAAx] thInv k) : Γ ⊢[PRAAx] thInv (succ k) := by
  have eP := pw_succ (Γ := Γ) (two : PTm n) k
  have eS := S_succ (Γ := Γ) k
  have exponent : Γ ⊢[PRAAx] num 3 * (succ k * succ k) ≐ num 3 * (k * k) + (num 6 * k + num 3) := by
    ipra_ring
  have eD := (congrPw2 exponent).eqTrans (pw_add two (num 3 * (k * k)) (num 6 * k + num 3))
  have term := le_congr (congrMul (.eqRefl _) eP) eD (theta_term k)
  exact le_congr (congrAdd (congrMul eP.eqSymm eS.eqSymm) eD.eqSymm) (congrMul eD.eqSymm eP.eqSymm)
    (cleared_geometric_step ih term)

/-- `Σ_{n=1}^{k} 4n² 2^{−3n²} ≤ 1 − 2^{−k}`, cleared over `2^{3k²}`. -/
theorem theta_sum (k : PTm n) :
    Γ ⊢[PRAAx] le (pw two k * Sk k + pw two (num 3 * (k * k))) (pw two (num 3 * (k * k)) * pw two k) := by
  have hall : Γ ⊢[PRAAx] Fm.all (thInv (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_thInv]
    · ipra_le 0 with 𝔞 (pw two (num 3 * (zero * zero))) * natEq (pw_zero (Γ := Γ) two) -
        𝔞 (pw two zero) * natEq (S_zero (Γ := Γ))
    · exact th_step Prf.hyp0
  have h := Prf.allE k hall
  rw [subst_thInv] at h
  simpa only [thInv, Syn.subst_var, Syn.inst_zero] using h

/-- The theta majorant sums to at most `1`: `S_k ≤ 2^{3k²}`. -/
theorem theta_sum_le_one (k : PTm n) : Γ ⊢[PRAAx] le (Sk k) (pw two (num 3 * (k * k))) := by
  refine mul_le_cancel_at (pw_pos' (Common.succ_pos one) k) ?_
  ipra_le sl (theta_sum k) + 𝔞 (pw two (num 3 * (k * k)))

end LeanProofs.IPRA.AnalyticNumberTheory.ZetaThetaSum
