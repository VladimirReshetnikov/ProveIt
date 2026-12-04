import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SmoothTruncated
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.TotientSumStep

/-!
# The prime step of the comparison `H ≤ G`

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, the proof of the
denominator bound `eq:sieve-denominator` (`eq:radical-bound`: "Summing over all possible radicals yields
`H_q(z) ≤ G_q(z)`").

For a modulus `a`, `F = z!` and a range `t`:

    S_a(t) = ∑_{1 ≤ m ≤ t} [m ∣ a^L] ⌊z!/m⌋        (`EulerDomination.Sm a L (z!) (t + 1)`),
    G_a(t) = ∑_{1 ≤ d ≤ t} [d ∣ a] ⌊z!/φ(d)⌋       (`TotientSumStep.Gs a z (t + 1)`).

**`prime_step`**: for a prime `p` with `gcd(p, a) = 1` and `t ≤ z`, if `S_a(t) ≤ G_a(t)` and
`S_{ap}(⌊t/p⌋) ≤ G_{ap}(⌊t/p⌋)`, then `S_{ap}(t) ≤ G_{ap}(t)`. Indeed

    p S_{ap}(t) ≤ p S_a(t) + S_{ap}(⌊t/p⌋) ≤ p G_a(t) + G_a(⌊t/p⌋) + W(⌊t/p⌋)
               ≤ p G_a(t) + (p − 1) W(t) + W(t) = p G_{ap}(t),

by `SmoothTruncated.trunc_step_succ`, `TotientSumStep.G_split` (at `t` and at `⌊t/p⌋`),
`TotientSumStep.W_scale` and the monotonicity of `W`. The radical grouping of the packet becomes this
recursion on the range; the induction over the range and over the primes is carried out separately.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.DenominatorPrimeStep

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerDomination (Sm)
open LeanProofs.IPRA.AnalyticNumberTheory.SmoothTruncated (trunc_step_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.TotientSumStep (Gs Ws G_split W_scale Ws_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel a factor `p ≥ 1` in an inequality. -/
theorem le_of_mul_le {p X Y : PTm n} (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] le (p * X) (p * Y)) : Γ ⊢[PRAAx] le X Y :=
  mul_le_cancel_at hp1 h

/-- `⌊x/p⌋ ≤ x` for `p ≥ 1`. -/
theorem quo_le {p : PTm n} (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) (x : PTm n) : Γ ⊢[PRAAx] le (quo x p) x :=
  Division.quo_le_self (x := x) hp1

/-- **The prime step**: `S_a(t) ≤ G_a(t)` and `S_{ap}(⌊t/p⌋) ≤ G_{ap}(⌊t/p⌋)` give `S_{ap}(t) ≤ G_{ap}(t)`,
for a prime `p` with `gcd(p, a) = 1` and `t ≤ z`. -/
theorem prime_step {p a L z t : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] gcd p a ≐ one)
    (htz : Γ ⊢[PRAAx] le t z)
    (h2 : Γ ⊢[PRAAx] le (Sm a L (fact z) (succ t)) (Gs a z (succ t)))
    (h3 : Γ ⊢[PRAAx] le (Sm (a * p) L (fact z) (succ (quo t p))) (Gs (a * p) z (succ (quo t p)))) :
    Γ ⊢[PRAAx] le (Sm (a * p) L (fact z) (succ t)) (Gs (a * p) z (succ t)) := by
  have hp1 := p_pos (prime_two hp)
  let u := quo t p
  let W := Ws p a z t
  have splitQuotient := (G_split hp hc z u).eqTrans
    (congrAdd (W_scale hp hc htz) (.eqRefl _))
  have scaleW := (succ_mul (pred p) W).eqSymm.eqTrans (congrMul hp1.eqSymm (.eqRefl W))
  have quotientBound : Γ ⊢[PRAAx] le (Gs (a * p) z (succ u)) (p * W) :=
    le_congr splitQuotient.eqSymm scaleW
      (add_le_add_left (pred p * W) (Ws_mono (quo_le hp1 u)))
  have combine := (mul_add p (Gs a z (succ t)) W).eqSymm.eqTrans
    (congrMul (.eqRefl p) (G_split hp hc z t).eqSymm)
  exact le_of_mul_le hp1 (le_congr (.eqRefl _) combine
    (le_trans (trunc_step_succ hp t)
      (Common.add_le_add (mul_le_mul_left p h2) (le_trans h3 quotientBound))))

end LeanProofs.IPRA.AnalyticNumberTheory.DenominatorPrimeStep
