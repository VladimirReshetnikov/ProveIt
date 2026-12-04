import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SieveRough
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-!
# Two facts behind the explicit sieve weights

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, `eq:explicit-sieve-weights`:
`y_r = μ(r) / (φ(r) G)` and `λ_d = d Σ_{r ∈ D, d ∣ r} μ(r/d) μ(r) / (φ(r) G)`, where `D` is the set of squarefree
`d ≤ z` coprime to `q` ("The set `D` is closed under taking positive divisors").

To state these weights with natural numbers, the common denominator of the `1/φ(r)`, `r ≤ z`, is taken to be `z!`.

* `phi_le`: `φ(r) ≤ r` for `r ≥ 1`;
* `phi_quo`: `φ(r) · (z! / φ(r)) = z!` for `1 ≤ r ≤ z`, since every positive number up to `z` divides `z!`
  (`Primes.dvd_fact`);
* `cop_dvd`: a divisor `d ≥ 1` of `r` is coprime to `q` when `r` is (for `q ≥ 1`);
* `g_supp`: `[gcd(d, q) = 1] · ([d ∣ r] [gcd(r, q) = 1]) = [d ∣ r] [gcd(r, q) = 1]`: the closure of the coprimality
  condition under divisors, as an identity of indicators.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightFacts

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_of_mul pos_of_one_le)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The totient divides the factorial -/

set_option linter.unusedVariables false in
/-- `φ(r) ≤ r` for `r ≥ 1`. -/
theorem phi_le {r : PTm n} (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) : Γ ⊢[PRAAx] le (phi r) r := by
  refine le_congr (.eqRefl _) (Common.mul_one_right r)
    (sum_le_uniform_bound (L := one) totBody (.allI (.impI ?_)))
  rw [inst2_tot, show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact Common.eqb_le_one _ _

/-- `φ(r) · (z! / φ(r)) = z!` for `1 ≤ r ≤ z`. -/
theorem phi_quo {r z : PTm n} (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hrz : Γ ⊢[PRAAx] le r z) :
    Γ ⊢[PRAAx] fact z ≐ phi r * quo (fact z) (phi r) := by
  have hp : Γ ⊢[PRAAx] phi r ≐ succ (pred (phi r)) := Order.phi_pos hr
  have hle : Γ ⊢[PRAAx] le (succ (pred (phi r))) z := le_congr hp (.eqRefl _) (le_trans (phi_le hr) hrz)
  have hd : Γ ⊢[PRAAx] dvd (phi r) (fact z) := dvd_congr_left hp.eqSymm (dvd_fact hle)
  exact eq_of_dvd' hp hd

/-! ## Coprimality passes to divisors -/

/-- A divisor `d ≥ 1` of `r` is coprime to `q ≥ 1` when `r` is. -/
theorem cop_dvd {d r q : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hdr : Γ ⊢[PRAAx] dvd d r) (hr : Γ ⊢[PRAAx] gcd r q ≐ one) : Γ ⊢[PRAAx] gcd d q ≐ one := by
  have e : Γ ⊢[PRAAx] r ≐ quo r d * d := (eq_of_dvd' hd hdr).eqTrans (mul_comm _ _)
  exact cop_of_mul (pos_of_one_le hq) ((congrGcd e.eqSymm (.eqRefl _)).eqTrans hr)

/-- `[gcd(d, q) = 1] · ([d ∣ r] [gcd(r, q) = 1]) = [d ∣ r] [gcd(r, q) = 1]` for `d ≥ 1`, `q ≥ 1`. -/
theorem g_supp {d r q : PTm n} (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] eqb (gcd d q) one * (eqb (rem r d) zero * eqb (gcd r q) one) ≐
      eqb (rem r d) zero * eqb (gcd r q) one := by
  let joint := eqb (rem r d) zero * eqb (gcd r q) one
  refine .orE (eq_or_ne joint zero) ?_ ?_
  · have absent : ((joint ≐ zero) :: Γ) ⊢[PRAAx] joint ≐ zero := Prf.hyp0
    exact (mul_eq_zero_of_right absent).eqTrans absent.eqSymm
  · have present : (neg (joint ≐ zero) :: Γ) ⊢[PRAAx] neg (joint ≐ zero) := Prf.hyp0
    have factors := Order.factors_ne_zero present
    have coprime := cop_dvd hq.wk hd.wk
      (Valuation.eq_of_eqb_ne factors.andE₁) (Valuation.eq_of_eqb_ne factors.andE₂)
    exact (congrMul (eqb_of_eq coprime) (.eqRefl _)).eqTrans (one_mul _)

end LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightFacts

export_ipra AnalyticNumberTheory.SieveWeightFacts (phi_quo)
