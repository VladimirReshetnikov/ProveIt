import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseIncrementSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerObservationRetiming

/-! Bring the linear phase term to the Dirichlet sum's phase and logarithm clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseIncrementRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (coefficient logClock logSample sample)
open ComplexPhaseMagnitude (sample_bound_three)
open ComplexPhaseOrdinateIncrement (step_coefficient_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianReciprocalHorner (qmul_associative)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open RetainedPhaseIncrementSamples (linearSample phaseClock)
open RetainedPrimePowerObservationRetiming (log_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal linear observation differs from the same product at the
Dirichlet clocks by at most `(B+6)/(D*2^v)`. The clock v may be any common
lower bound on the phase and logarithm precisions. -/
theorem linear_sample_retime (s p l v N tpos tneg D B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hvp : Γ ⊢[PRAAx] le v p) (hvl : Γ ⊢[PRAAx] le v l)
    (hps : Γ ⊢[PRAAx] le p s) (hls : Γ ⊢[PRAAx] le l s) :
    Γ ⊢[PRAAx] distanceBounded (linearSample s N tpos tneg D)
      (qmul (coefficient one zero D) (qmul (sample p N tpos tneg D) (logSample l N)))
      (B+num 6) (D*unit v) := by
  let P := phaseClock s N tpos tneg D
  let L := logClock P N one zero D
  let a := sample P N tpos tneg D
  let b := sample p N tpos tneg D
  let u := logSample L N
  let w := logSample l N
  let c := coefficient one zero D
  have hP : Γ ⊢[PRAAx] le s P := le_add_right _ _
  have hL : Γ ⊢[PRAAx] le P L := le_add_right _ _
  have hv := unit_positive (Γ := Γ) v
  have phase := distance_radius_mono_den hv (unit_monotone hvp)
    (ComplexPhase.later_error p P N tpos tneg D hN (le_trans hps hP))
  have log := distance_radius_mono_den hv (unit_monotone hvl)
    (log_later N l L hN (le_trans hls (le_trans hP hL)))
  have near := product_distance a b u w one two (unit v) B (num 3) hv phase log
    (log_sample_bounded L N B hN hB) (sample_bound_three p N tpos tneg D (.andI hN hD))
  have scaled := distance_mul_left hD hv (step_coefficient_bound D hD) near
  exact distance_congr ((qmul_commutative c (qmul a u)).eqTrans (qmul_associative a u c))
    (.eqRefl _) (by ipra_ring) (.eqRefl _) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPhaseIncrementRetiming
