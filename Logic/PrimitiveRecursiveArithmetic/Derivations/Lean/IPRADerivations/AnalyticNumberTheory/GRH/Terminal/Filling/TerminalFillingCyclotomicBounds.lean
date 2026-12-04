import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingCyclotomicReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingIntegralReading
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Place bounds for the original unit-node filling values

The original coefficient table is integral. At a unit node each monomial
has norm one under every embedding, so the evaluated product of minors is
integral at every ultrametric place. At a complex embedding its norm is at
most the sum of the absolute values of the original integral coefficients.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingCyclotomicReading (unitNode mapped_unit_node_power_norm coefficientUnitSample)
open TerminalFillingDeterminantReading (fillingLabelsIn)
open TerminalFillingIntegralReading (markedIntegers read_marked_integer)
open TerminalFillingPolynomialRows (commonHorizon)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- At a unit node the original coefficient table evaluates as an exact sum of integer
coefficients times unit powers, under every embedding into a normed field. -/
theorem mapped_coefficient_unit_sample {K : Type*} [NormedField K] (f : ℂ →+* K)
    (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := termValue (commonHorizon F B b d r s) e
    f (coefficientUnitSample F B b d r s e i j) =
      ∑ a : Fin (H+1), (markedIntegers F B b d r s e labels i a : K) * f (unitNode H j ^ a.val) := by
  intro H
  unfold coefficientUnitSample
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, read_marked_integer F B b d r s e labels i a, map_intCast]

/-- The exact evaluated filling row is integral at every ultrametric place. -/
theorem coefficient_unit_sample_ultrametric {K : Type*} [NormedField K] [IsUltrametricDist K] (f : ℂ →+* K)
    (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    ‖f (coefficientUnitSample F B b d r s e i j)‖ ≤ 1 := by
  let H := termValue (commonHorizon F B b d r s) e
  let z (a : Fin (H+1)) : K := (markedIntegers F B b d r s e labels i a : K) * f (unitNode H j ^ a.val)
  rw [mapped_coefficient_unit_sample f F B b d r s e labels i j]
  change ‖∑ a, z a‖ ≤ 1
  have nonempty : (Finset.univ : Finset (Fin (H+1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  refine (IsNonarchimedean.apply_sum_le_sup (IsUltrametricDist.isNonarchimedean_norm (R := K)) nonempty (l := z)).trans ?_
  apply Finset.sup'_le
  intro a _
  simpa only [z, norm_mul, mapped_unit_node_power_norm, mul_one] using
    IsUltrametricDist.norm_intCast_le_one K (markedIntegers F B b d r s e labels i a)

/-- At each complex embedding the evaluated filling value is bounded by the absolute integral
coefficient sum of the same row. -/
theorem coefficient_unit_sample_archimedean (f : ℂ →+* ℂ)
    (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := termValue (commonHorizon F B b d r s) e
    ‖f (coefficientUnitSample F B b d r s e i j)‖ ≤
      ∑ a : Fin (H+1), |(markedIntegers F B b d r s e labels i a : ℝ)| := by
  intro H
  rw [mapped_coefficient_unit_sample f F B b d r s e labels i j]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simpa only [norm_mul, mapped_unit_node_power_norm, mul_one, Complex.norm_intCast] using
    (le_rfl : |(markedIntegers F B b d r s e labels i a : ℝ)| ≤ |(markedIntegers F B b d r s e labels i a : ℝ)|)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicBounds
