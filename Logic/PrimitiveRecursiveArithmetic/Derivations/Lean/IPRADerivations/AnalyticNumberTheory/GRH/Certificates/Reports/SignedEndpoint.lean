import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ExcessReading
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff
import IPRADerivations.Core.Pairing
import IPRADerivations.Foundations.NegativeTranslation

/-!
# GRH in iPRA, step 2: the closed judgment from two signed dyadic bounds

The endpoint of the iPRA translation of Dirichlet GRH
(`Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation`, Section "Formal artifacts",
obligations F1 and E1). With the terms of `GRH/Primes/Bounds/ExcessReading` under the two binders of the
sentence (`d₀ = var 1`, `t = var 0`), put `n = t + 100`, `a = b(A_m(2n))`, `b = b(A_m(n))`,
`A` the allowance and `h = isqrt n` (`Core/Pairing`). The remaining analytic content is
exactly the pair of open inequalities

  `forwardBound`:  `a ≤ 2b + h·A`,      `backwardBound`:  `2b ≤ a + h·A`,

and `grh_of_signed_bounds` derives `Prf PRAAx [] RiemannIPRA.GRH` from their derivations.
The derivation is assembled from existing library lemmas only: `AbsDiff.absd_le` turns the
two bounds into `|a − 2b| ≤ h·A`, `sq_le_sq` and `isqrt_le` give `D² ≤ (hA)² ≤ n A²`, and
`readExcess` identifies `D² ∸ n A²` with the compiled symbol.

Classical premises suffice: the two bounds are quantifier-free, so derivations in classical
PRA transfer by `NegativeTranslation.qf_conservative` (`grh_of_classical_signed_bounds`), and a
classical derivation of the sentence itself transfers by `proof_translation`, the sentence
being its own negative translation (`grh_of_classical`). This is the form in which the
analytic argument, run in a system Π⁰₂-conservative over PRA such as WKL₀, would be
delivered.

This module replaces the standalone files `ObjectEndpoint.lean`, `PacketEndpoint.lean`,
`OptionalRoot.lean` and `GRHEndpointAdapter.lean` of `docs/ipra_translation/formal/lean`,
whose order lemmas, floor square root and adapter are already in `Core` and `Foundations`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_le)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx proof_translation qf_conservative)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The object-level arithmetic of the endpoint, in any context: if `|a − 2b| ≤ r·A` and
`r·r ≤ N`, then `D² ∸ N·A² = 0` for `D = |a − 2b|`. -/
theorem excess_zero_of_gap {a b r A N : PTm k}
    (hD : Γ ⊢[PRAAx] le (gapTm a b) (r * A)) (hr : Γ ⊢[PRAAx] le (r * r) N) :
    Γ ⊢[PRAAx] monus (gapTm a b * gapTm a b) (N * (A * A)) ≐ zero :=
  le_trans (sq_le_sq hD) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (A * A) hr))

/-- `b(A_m(n))` under the two binders. -/
abbrev lowAt : PTm 2 := loTm (Syn.var 1) (Syn.var 0)
/-- `b(A_m(2n))` under the two binders. -/
abbrev highAt : PTm 2 := hiTm (Syn.var 1) (Syn.var 0)
/-- `h = ⌊√n⌋`. -/
abbrev rootAt : PTm 2 := isqrt (cutoffTm (Syn.var 0))
/-- The price `h·A` of the floor square root. -/
abbrev priceAt : PTm 2 := rootAt * budgetTm (Syn.var 1) (Syn.var 0)

/-- The upper signed bound `b(A_m(2n)) ≤ 2 b(A_m(n)) + ⌊√n⌋·A`. -/
abbrev forwardBound : Fm PTm 2 := le highAt ((lowAt + lowAt) + priceAt)
/-- The lower signed bound `2 b(A_m(n)) ≤ b(A_m(2n)) + ⌊√n⌋·A`. -/
abbrev backwardBound : Fm PTm 2 := le (lowAt + lowAt) (highAt + priceAt)

/-- The closed judgment from the two signed bounds, derived in iPRA with empty context. -/
theorem grh_of_signed_bounds (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] forwardBound)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] backwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  refine .allI (.allI ?_)
  exact (readExcess (Syn.var 1) (Syn.var 0)).eqTrans
    (excess_zero_of_gap (absd_le forward backward) (isqrt_le _))

/-- The sentence is its own negative translation: its matrix is an equation. -/
theorem trN_GRH : Foundations.NegativeTranslation.trN RiemannIPRA.GRH = RiemannIPRA.GRH := rfl

/-- A derivation in classical PRA of the sentence gives one in iPRA. -/
theorem grh_of_classical (h : ([] : List (Fm PTm 0)) ⊢[CPRAAx] RiemannIPRA.GRH) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  have t := proof_translation h
  rw [trN_GRH] at t
  exact t

/-- Classical-PRA derivations of the two signed bounds give the closed iPRA judgment. -/
theorem grh_of_classical_signed_bounds
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] forwardBound)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] backwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_signed_bounds (qf_conservative (le_QF _ _) forward) (qf_conservative (le_QF _ _) backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
