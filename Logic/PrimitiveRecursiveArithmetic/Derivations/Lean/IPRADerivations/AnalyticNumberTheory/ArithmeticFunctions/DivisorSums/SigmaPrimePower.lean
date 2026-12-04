import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.SigmaMult

/-!
# `σ` at a prime power (`robin_ipra_research_2026-11-19`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `report.tex`, proof of `thm:three`: "Finite geometric
summation gives `A(n) = Π (1 − p_i^{−a_i−1})/(1 − p_i^{−1})`", and `lcm_bridge.tex` ("the finite geometric-series
formula").

For a prime `p` and `a ≥ 0`:

* `sigma_step`: `σ(p · p^a) = p σ(p^a) + 1`, the exponent-one case of `SigmaR.sigr_step`;
* `sigma_pow`: `(p − 1) σ(p^a) + 1 = p^{a+1}`, the finite geometric series.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SigmaPrimePower

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.SigmaMult (sig)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sig_congr {K K' : PTm n} (h : Γ ⊢[PRAAx] K ≐ K') : Γ ⊢[PRAAx] sig K ≐ sig K' :=
  congrAp2 _ (congrSucc h) h

/-- `σ(1) = 1`. -/
theorem sig_one : Γ ⊢[PRAAx] sig one ≐ one :=
  (SigmaR.sigr_one_exp one).eqSymm.eqTrans (SigmaR.sigr_one one)

/-! ## The recursion `σ(p^{a+1}) = p σ(p^a) + 1` -/

theorem sigma_step {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a : PTm n) :
    Γ ⊢[PRAAx] sig (p * pw p a) ≐ p * sig (pw p a) + one :=
  (SigmaR.sigr_one_exp _).eqSymm.eqTrans
    ((SigmaR.sigr_step hp a one).eqTrans
      (congrAdd (congrMul (Common.pw_one p) (SigmaR.sigr_one_exp _)) (.eqRefl _)))

/-- `(p − 1) σ(p^a) + 1 = p^{a+1}`: the finite geometric series. -/
theorem sigma_pow {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a : PTm n) :
    Γ ⊢[PRAAx] pred p * sig (pw p a) + one ≐ pw p (succ a) := by
  have series := (SigmaR.sigr_one_exp (pw p a)).eqSymm.eqTrans
    ((SigmaR.sigr_pow hp a one).eqTrans (congrAp2 _ (.eqRefl _) (Common.pw_one p)))
  refine (congrAdd (congrMul (.eqRefl _) series) (.eqRefl _)).eqTrans ?_
  refine GeometricSum.sum_eq_pow SigmaR.geoB (succ a) p
    ((prime_eq_succ_pred hp).eqTrans (succ_eq_add_one _)) (.allI (.impI ?_))
  have read : inst2 SigmaR.geoB (var 0) (Syn.shift p) = pw (Syn.shift p) (var 0) := by simp [inst2, SigmaR.geoB]
  rw [read]
  exact .eqRefl _

end LeanProofs.IPRA.AnalyticNumberTheory.SigmaPrimePower

export_ipra AnalyticNumberTheory.SigmaPrimePower (pos_pw sig_congr sigma_pow)
