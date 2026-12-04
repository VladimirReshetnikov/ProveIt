import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservationTail
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-!
# Coherence of the Machin arctangent samples

At arbitrary prefix length and extension, bound the difference of
the two original samples by the geometric majorant for the literal
omitted tail.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctangentCoherence

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (arctanSample)
open CharacterPiObservationTail (arctanTail arctanTailBody prefix_difference
  tail_decay tail_denominator_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact finite omitted tail has a bound uniform in its length. -/
theorem arctan_tail_bounded (b p N : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] bounded (arctanTail b p N) (num 8) (num 7*(b*pw (num 8) p)) :=
  GaussianGeometricSumBounds.sum_bound arctanTailBody N (pairT p b) (b*pw (num 8) p)
    (tail_denominator_positive b p hb) (tail_decay b p hb)

/-- Coherence of the actual rational observations at a prefix and a longer truncation. -/
theorem arctan_sample_distance (b p N : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] distanceBounded (arctanSample b (p+N)) (arctanSample b p)
      (num 8) (num 7*(b*pw (num 8) p)) :=
  bound_congr (prefix_difference b p N).eqSymm (.eqRefl _) (.eqRefl _)
    (arctan_tail_bounded b p N hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctangentCoherence
