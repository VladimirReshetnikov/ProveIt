import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicProgressions
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionCount

/-!
# The harmonic GRH endpoint needs only divisors up to the square root

Large divisors use the exact count of distinct prime-power rows in their
residue. The two harmonic estimates supply the other divisor columns.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicSmallDivisors

open_ipra
open ComparatorDyadicWeights (comparatorWeightPrecision)
open ComparatorHarmonicProgressions (comparatorHarmonicAllowance
  report_floor_gap_of_harmonic)

/-- The two signed harmonic estimates for the small divisors suffice for
the original closed iPRA GRH judgment. -/
theorem grh_of_small_divisor_harmonic_gaps
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) (Syn.shift (degreeTm (var 1))) ⟶
        le (var 0) (isqrt (Syn.shift (cutoffTm (var 0)))) ⟶
        ComparatorHarmonicProgressions.harmonicProgressionGap (Syn.shift comparatorWeightPrecision) (Syn.shift (cutoffTm (var 0)))
          (var 0) (Syn.shift (comparatorHarmonicAllowance (var 0))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply ComparatorProgressionCount.grh_of_comparator_small_divisor_gaps
  refine .impI ?_
  have small := Prf.impE h.wk Prf.hyp0
  exact .allI (.impI (.impI (report_floor_gap_of_harmonic
    (Prf.impE (Prf.impE small.allOpen.wk.wk Prf.hyp1) Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorHarmonicSmallDivisors
