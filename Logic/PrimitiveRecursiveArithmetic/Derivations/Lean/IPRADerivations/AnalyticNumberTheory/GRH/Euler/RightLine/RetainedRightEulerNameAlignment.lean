import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerOrdinateRecoding
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedSchedule

/-! The Euler factor at the refined right-edge cutoff and shared clock
approximates the canonical Euler name at the original coarse ordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightEulerNameAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open ComplexQuarticDyadicTail (dyadic)
open RawCharacterPrunedSampling (inputPrecision)
open RetainedPrimePowerEulerLine (prefixSample)
open RetainedPrimePowerEulerName (clock charClock shell)
open RetainedEulerOrdinateRecoding (scaled_prefix_against_name)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedRightStridedSchedule
  (cutoff cutoff_power cutoff_positive refinement mesh stage precision characterPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem clock_at_stage (s L : PTm n) (hL : Γ ⊢[PRAAx] le (s+num 32) L) :
    Γ ⊢[PRAAx] le (clock s) (stage L) := by
  have reserve : Γ ⊢[PRAAx] le (clock s) (num 4*(s+num 32)) :=
    le_of_eq_add (d := num 95) (by unfold clock shell; ipra_ring)
  have last : Γ ⊢[PRAAx] le (num 4*L) (stage L) :=
    le_of_eq_add (d := num 4*L) (by unfold stage; ipra_ring)
  exact le_trans (le_trans reserve (mul_le_mul_left (num 4) hL)) last

private theorem canonical_cutoff_bound (s q L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (s+num 32) L) :
    Γ ⊢[PRAAx] le (dyadic (shell s)) (cutoff q L) := by
  have exp : Γ ⊢[PRAAx] le (two*shell s) (num 256*L) := by
    have first : Γ ⊢[PRAAx] le (two*shell s) (two*(s+num 32)) :=
      le_of_eq_add (d := num 54) (by unfold shell; ipra_ring)
    have last : Γ ⊢[PRAAx] le (two*L) (num 256*L) :=
      le_of_eq_add (d := num 254*L) (by ipra_ring)
    exact le_trans (le_trans first (mul_le_mul_left two hL)) last
  exact le_trans (unit_monotone exp)
    (le_congr (one_mul _) (cutoff_power q L).eqSymm
      (mul_le_mul_right (unit (num 256*L)) hq))

/-- At a refined vertex corresponding to the original ordinate j,
the actual finite Euler factor uses the canonical Euler value at j
up to the requested dyadic precision. -/
theorem scheduled_euler_prefix_against_name (s q ordinal S H j L : PTm n)
    (hs : Γ ⊢[PRAAx] RetainedPrimePowerEulerName.source q ordinal S)
    (hL : Γ ⊢[PRAAx] le (s+num 32) L) :
    let M := cutoff q L
    let X := succ (pred M)
    let D := mesh S L
    let J := j*refinement L
    let p := precision L
    let c := characterPrecision L
    let K := cutoffClock X (inputPrecision (stage L) M) p J (D*H) D
    Γ ⊢[PRAAx] distanceBounded (prefixSample X q ordinal c p K p J (D*H) D)
      (ap2 RetainedPrimePowerEulerName.nameF s (RetainedPrimePowerEulerName.data q ordinal j (S*H) S))
      one (unit s) := by
  let M := cutoff q L
  let X := succ (pred M)
  let m := refinement L
  let D := mesh S L
  let J := j*m
  let p := precision L
  let c := characterPrecision L
  let P := inputPrecision (stage L) M
  let K := cutoffClock X P p J (D*H) D
  have hq := hs.andE₁
  have equalCut : Γ ⊢[PRAAx] M ≐ X := Common.pos_of_one_le (cutoff_positive q L hq)
  have hX := le_congr (.eqRefl _) equalCut (canonical_cutoff_bound s q L hq hL)
  have hstage := clock_at_stage s L hL
  have hphase : Γ ⊢[PRAAx] le (clock s) p :=
    le_trans hstage (le_of_eq_add (d := num 1016*L) (by unfold stage p precision; ipra_ring))
  have hc : Γ ⊢[PRAAx] le (charClock s) c := add_le_add_right (num 552) hphase
  have hK : Γ ⊢[PRAAx] le (clock s) K :=
    le_trans hstage (le_trans (le_add_right (stage L) (GaussianRootSchedule.binaryLength M))
      (clock_accepts_floor X P p J (D*H) D))
  have ordinate : Γ ⊢[PRAAx] (S*H)*m ≐ D*H := by unfold m D mesh; ipra_ring
  have tableEq : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.data q ordinal c p K p J ((S*H)*m) D ≐
      RetainedPrimePowerEulerLine.data q ordinal c p K p J (D*H) D := by
    ipra_congr (RetainedPrimePowerEulerLine.data (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,ordinate,.eqRefl _]
      using [RetainedPrimePowerEulerLine.subst_data]
  have read := GaussianRationalFiniteSum.sum_index_congr RetainedPrimePowerEulerLine.body (.eqRefl X) tableEq
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (scaled_prefix_against_name s X q ordinal c p K p j (S*H) S m
      hs (GaussianCoefficientNameBounds.unit_positive (num 4*L)) hX hc hphase hK hphase)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightEulerNameAlignment
