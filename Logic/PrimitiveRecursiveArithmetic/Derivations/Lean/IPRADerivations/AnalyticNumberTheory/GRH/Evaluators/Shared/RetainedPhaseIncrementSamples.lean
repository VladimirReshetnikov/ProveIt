import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseOrdinateIncrement
import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedSmallPerturbationTransport

/-! Read the phase increment on the literal sampled phase and harmonic-log clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseIncrementSamples

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (coefficient data exponentF exponentData logClock logSample nameF sample name_regular)
open ComplexPhaseOrdinateIncrement (phase_succ_rate)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNamedInverseRate (rate_at rateDenominator rateNumerator denominator_positive)
open GaussianNamedSmallPerturbationTransport (productClock product_at recode_fixed)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseClock (s N tpos tneg D : PTm n) : PTm n :=
  productClock nameF exponentF (data N tpos tneg D) (exponentData N one zero D) s

def linearSample (s N tpos tneg D : PTm n) : PTm n :=
  let p := phaseClock s N tpos tneg D
  qmul (sample p N tpos tneg D) (qmul (logSample (logClock p N one zero D) N) (coefficient one zero D))

ipra_subst phaseClock [productClock,one,PTm.subst_succ,PTm.subst_zero]
ipra_subst linearSample [one,PTm.subst_succ,PTm.subst_zero]

/-- Read back the first-order term at the clocks of the original
multiplication program. Both normalization steps cancel on canonical products. -/
theorem linear_sample_at (s N tpos tneg D : PTm n) :
    Γ ⊢[PRAAx] ap2 (multiplyF nameF exponentF) s
      (multiplyData nameF exponentF (data N tpos tneg D) (exponentData N one zero D)) ≐
      linearSample s N tpos tneg D := by
  let p := phaseClock s N tpos tneg D
  let z := qmul (logSample (logClock p N one zero D) N) (coefficient one zero D)
  have read : Γ ⊢[PRAAx] ap2 exponentF p (exponentData N one zero D) ≐ z :=
    (ComplexPhase.exponent_at p N one zero D).eqTrans (recode_fixed z (qmul_canonical _ _))
  exact (product_at nameF exponentF (data N tpos tneg D) (exponentData N one zero D) s).eqTrans
    (qmul_congr (.eqRefl _) read)

def errorDenominator (D p s : PTm n) : PTm n := D*D*unit p*unit s

def errorNumerator (B D p s : PTm n) : PTm n :=
  num 8*(B*B)*unit p*unit s+D*D*(unit p+num 7*unit s)

ipra_subst errorDenominator
ipra_subst errorNumerator

/-- The two exact phase samples at precision p agree with the
linear term read at precision s up to the quadratic and clock errors. -/
theorem literal_phase_increment (N tpos tneg D B p s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded (qsub (sample p N (succ tpos) tneg D) (sample p N tpos tneg D))
      (linearSample s N tpos tneg D) (errorNumerator B D p s) (errorDenominator D p s) := by
  let F := GaussianNamedDifference.nameF nameF nameF
  let G := multiplyF nameF exponentF
  let x := data N tpos tneg D
  let y := data N (succ tpos) tneg D
  let v := exponentData N one zero D
  let X := GaussianNamedDifference.data y x
  let Y := multiplyData nameF exponentF x v
  let H := D*D
  let W := rateDenominator H p s
  let A := rateNumerator (num 8*(B*B)) H p s
  have hW : Γ ⊢[PRAAx] le one W := denominator_positive H p s (positive_product D D hD hD)
  have difference := GaussianNamedDifference.sample_error nameF nameF y x p
    (name_regular N (succ tpos) tneg D hN) (name_regular N tpos tneg D hN)
  have reverse := distance_symmetric _ _ _ _ (unit_positive p) difference
  have enlarged := distance_radius_mono _ _ _ _ (num 6*H*unit s) W (unit_positive p) hW
    (le_of_eq_add (d := zero) (by dsimp only [W,rateDenominator]; ipra_ring)) reverse
  have second : Γ ⊢[PRAAx] distanceBounded (ap2 F p X) (ap2 G s Y) A W :=
    rate_at F G X Y (num 8*(B*B)) H p s (phase_succ_rate N tpos tneg D B hN hD hB hBD)
  have joined := distance_triangle_same _ _ _ _ _ _ hW enlarged second
  exact distance_congr (.eqRefl _) (linear_sample_at s N tpos tneg D)
    (by dsimp only [A,H,rateNumerator,errorNumerator]; ipra_ring) (.eqRefl _) joined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseIncrementSamples
