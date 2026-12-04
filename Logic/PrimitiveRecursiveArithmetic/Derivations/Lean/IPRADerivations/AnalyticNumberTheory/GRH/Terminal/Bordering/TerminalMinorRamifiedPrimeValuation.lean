import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMinorInertPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalRamifiedPrimeNorm

/-!
# The ramified prime charge of an actual retained value minor

The original support bit certifies the nonzero minor. Its squared
norm reads the signed Gaussian valuation at the prime over two
directly from the two coordinates, including the primitive parity
correction. This charges the prime with residue degree one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorRamifiedPrimeValuation

open_ipra
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRowMinorSupport (minorSupportBit minor_support_reflection)
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero value place_factor_of_value inverse_place_factor_of_value)
open GaussianScalarDeterminant (scalar_det_canonical)
open GaussianRationalMetric (qnormSq)
open GaussianRationalRamifiedPrimeNorm (coefficientValuation squared_norm_valuation)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_minor_valuation (A b N j : PTm n) (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one) :
    let q := retainedMinor A b N j
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value two (qnormSq q)) (coefficientValuation q) :=
  squared_norm_valuation (retainedMinor A b N j) (scalar_det_canonical _ _)
    ((minor_support_reflection A b N j).iffMp hs).andE₂

theorem retained_minor_place_factors (A b N j : PTm n) (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one) :
    let q := retainedMinor A b N j
    let z := qnormSq q
    let v := coefficientValuation q
    Γ ⊢[PRAAx]
      (placeFactor two (zabs (numeratorOf z)) (denominatorOf z) ≐ pw two (monus v.pos v.neg)) ⋏
      (placeFactor two (denominatorOf z) (zabs (numeratorOf z)) ≐ pw two (monus v.neg v.pos)) :=
  let hv := (retained_minor_valuation A b N j hs).andE₂
  .andI (place_factor_of_value two _ _ prime_two hv) (inverse_place_factor_of_value two _ _ prime_two hv)

theorem retained_minor_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      nonzero (qnormSq q) ⋏ ZT.eq (value two (qnormSq q)) (coefficientValuation q)) :=
  closeUniv 4 (.impI (retained_minor_valuation _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorRamifiedPrimeValuation
