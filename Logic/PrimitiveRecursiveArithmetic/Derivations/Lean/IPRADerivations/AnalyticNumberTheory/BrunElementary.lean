import IPRADerivations.Core.Parity
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.Header

/-!
# Elementary inequalities of the Brun convergence argument

Packet: `analytic-number-theory/brun_ipra_2026-11-15`, `sections/05_convergence.tex`:

* Lemma `lem:polynomial`: "For every `t ≥ 0`, `(t + 1)² ≤ 2^{2t}`", by "induction on a quantifier-free
  numerical inequality" (`sq_le_pow`);
* `eq:telescope-step`: `1/(j + 1)² ≤ 1/(j (j + 1)) = 1/j − 1/(j + 1)`, cleared of denominators
  (`telescope_step`: `j (j + 1) ≤ (j + 1)²` and `(j + 1) = j + 1` for the difference of the two unit
  fractions, i.e. `(j + 1) − j = 1` over the common denominator `j (j + 1)`).

The sieve weights, the dyadic counting theorem and the reciprocal tail are not derived here.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The linear bound `t + 1 ≤ 2^t`, before squaring it for the Brun estimate. -/
theorem succ_le_two_pow (t : PTm n) : Γ ⊢[PRAAx] le (succ t) (pw two t) := by
  refine .orE (zero_or_succ t) ?_ ?_
  · exact le_congr (congrSucc Prf.hyp0).eqSymm
      ((congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_zero two)).eqSymm (le_refl one)
  · let p := pred t
    let Δ := (t ≐ succ p) :: Γ
    have ht : Δ ⊢[PRAAx] t ≐ succ p := Prf.hyp0
    have h := pw_bernoulli_unit (Γ := Δ) one p
    have e := natEq (congrAp2 powF ht (.eqRefl two))
    ipra_le sl h with e - natEq ht + natEq (pw_base_one (Γ := Δ) (succ p)) + 𝔞 (succ p) * natEq (pw_base_one (Γ := Δ) p)

/-- `lem:polynomial`: `(t + 1)² ≤ 2^{2t}`. -/
theorem sq_le_pow (t : PTm n) : Γ ⊢[PRAAx] le (succ t * succ t) (pw two (two * t)) :=
  le_congr (.eqRefl _)
    ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two t t)).eqSymm
    (sq_le_sq (succ_le_two_pow t))

theorem sq_base : Γ ⊢[PRAAx] le (succ (zero : PTm n) * succ zero) (pw two (two * zero)) :=
  sq_le_pow zero

theorem sq_step {t : PTm n} (_ih : Γ ⊢[PRAAx] le (succ t * succ t) (pw two (two * t))) :
    Γ ⊢[PRAAx] le (succ (succ t) * succ (succ t)) (pw two (two * succ t)) :=
  sq_le_pow (succ t)

/-- `eq:telescope-step`, cleared: `j (j + 1) ≤ (j + 1)²`, so `1/(j + 1)² ≤ 1/(j (j + 1))`. -/
theorem telescope_step (j : PTm n) : Γ ⊢[PRAAx] le (j * succ j) (succ j * succ j) := by
  ipra_le 𝔞 j + 1

end LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary
