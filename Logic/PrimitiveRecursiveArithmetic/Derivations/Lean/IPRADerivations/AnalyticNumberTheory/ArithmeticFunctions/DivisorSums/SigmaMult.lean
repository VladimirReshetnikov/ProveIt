import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.SigmaR

/-!
# Multiplicativity of the divisor sum `σ` (`robin_ipra_research_2026-11-19`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/lcm_bridge.tex` ("multiplicativity of `σ`")
and `report.tex` (`thm:three`, Robin's inequality for integers with at most three distinct prime factors, where `σ` of a
product of coprime prime powers is the product of the factors' `σ`).

* `sig K = Σ_{d ≤ K} [d ∣ K] d` (`sB`, `sig`);
* `sigma_mul`: `σ(mN) = σ(m) σ(N)` for `m, N ≥ 1` with `gcd(m, N) = 1`, by specializing `SigmaR.sigr_mul` at exponent one.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SigmaMult

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorFactor
open LeanProofs.IPRA.Probability.Lotus (cmB inst2_cmB sum_const_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb')

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `Σ_{b<N+1} [b ∣ N] (ab) = a σ(N)`. -/
theorem inner_sum (a m N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (riB (var 0))) (succ N) (pairT a (Xp m N y)) ≐ a * sig N := by
  refine Prf.eqTrans ?_ (sum_const_mul sB (succ N) a N)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [inst2_cmB, inst2_sB, shift_pairT]
  refine (riB_at (var 0) _ _ _ _ _).eqTrans ?_
  rw [inst2_v0]
  refine Prf.eqTrans ?_ (congrMul (fst_pair _ _).eqSymm
    (congrMul (congrEqb' (congrAp2 remF (snd_pair _ _).eqSymm (.eqRefl _)) (.eqRefl _)) (.eqRefl _)))
  ipra_ring

/-- `σ(mN) = σ(m) σ(N)` for coprime `m, N ≥ 1`. -/
theorem sigma_mul {m N : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hc : Γ ⊢[PRAAx] gcd m N ≐ one) : Γ ⊢[PRAAx] sig (m * N) ≐ sig m * sig N :=
  (SigmaR.sigr_one_exp (m * N)).eqSymm.eqTrans
    ((SigmaR.sigr_mul hm hN hc one).eqTrans (congrMul (SigmaR.sigr_one_exp m) (SigmaR.sigr_one_exp N)))

end LeanProofs.IPRA.AnalyticNumberTheory.SigmaMult

export_ipra AnalyticNumberTheory.SigmaMult (sig sigma_mul)
