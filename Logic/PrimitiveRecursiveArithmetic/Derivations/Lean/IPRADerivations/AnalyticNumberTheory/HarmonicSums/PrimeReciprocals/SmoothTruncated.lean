import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SieveRecursion

/-!
# The prime step for truncated smooth harmonic sums

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, the proof of the
denominator bound `eq:sieve-denominator` (through `eq:radical-bound`): the smooth part of the harmonic sum is
compared prime by prime.

For `Sm(a; N) = ∑_{m < N} [m ≥ 1][m ∣ a^L] ⌊F/m⌋`, `EulerDomination.prime_step_truncated`
reindexes the multiples `m = k p < N` to shorten the range of the last sum.

    p · Sm(ap; N) ≤ p · Sm(a; N) + Sm(ap; ⌈N/p⌉)                                 (**`trunc_step`**),

and for `N = t + 1` the new range is `⌊t/p⌋ + 1` (`trunc_step_succ`). This is the inequality
`S_{ap}(t) ≤ S_a(t) + p^{−1} S_{ap}(⌊t/p⌋)` that the comparison with the truncated sum `∑_{d ≤ t} μ(d)²/φ(d)`
iterates.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SmoothTruncated

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.SumReindex (cM)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination (Sm gB prime_step_truncated)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveRecursion (cM_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The truncated prime step**: `p · Sm(ap; N) ≤ p · Sm(a; N) + Sm(ap; ⌈N/p⌉)`. -/
theorem trunc_step {p a L F : PTm n} (hp : Γ ⊢[PRAAx] prime p) (N : PTm n) :
    Γ ⊢[PRAAx] le (p * Sm (a * p) L F N) (p * Sm a L F N + Sm (a * p) L F (cM N p)) :=
  prime_step_truncated hp N

/-- At `N = t + 1`: `p · Sm(ap; t + 1) ≤ p · Sm(a; t + 1) + Sm(ap; ⌊t/p⌋ + 1)`. -/
theorem trunc_step_succ {p a L F : PTm n} (hp : Γ ⊢[PRAAx] prime p) (t : PTm n) :
    Γ ⊢[PRAAx] le (p * Sm (a * p) L F (succ t)) (p * Sm a L F (succ t) + Sm (a * p) L F (succ (quo t p))) :=
  le_congr (.eqRefl _)
    (congrAdd (.eqRefl _) (congrAp2 (sumF gB) (cM_succ (prime_eq_succ_pred hp)) (.eqRefl _)))
    (trunc_step hp (succ t))

end LeanProofs.IPRA.AnalyticNumberTheory.SmoothTruncated
