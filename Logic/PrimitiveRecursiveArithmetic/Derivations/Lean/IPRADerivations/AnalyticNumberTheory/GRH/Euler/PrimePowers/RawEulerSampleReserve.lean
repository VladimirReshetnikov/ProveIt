import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude

/-!
# Strict magnitude reserve for the scheduled raw Euler weight

The report guard gives a rational upper bound less than one for the
original rounded real weight at every integer base at least two.
The bound survives multiplication by the original phase at its
specified precision.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawEulerSampleReserve

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product)
open ComplexQuarticVariation (weight weight_bound weightedPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem numeral_reserve : Γ ⊢[PRAAx]
    le (pw (num 16) (num 8)) (two * pw (num 15) (num 8)) := by
  have h : Γ ⊢[PRAAx] le (num (16^8)) (two * num (15^8)) :=
    le_of_eq_add (d := num 830813954) (by ipra_ring)
  exact le_congr (pw_numeral 16 8).eqSymm (congrMul (.eqRefl _) (pw_numeral 15 8).eqSymm) h

private theorem power_reserve (N a b : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hab : Γ ⊢[PRAAx] le b (num 8*a)) :
    Γ ⊢[PRAAx] le (pw (num 16) b) (pw N a * pw (num 15) b) := by
  let A : PTm n := num 16
  let B : PTm n := num 15
  let k := num 8*a
  let r := monus k b
  have h0 : Γ ⊢[PRAAx] le (pw A (num 8)) (N * pw B (num 8)) :=
    le_trans numeral_reserve (mul_le_mul_right (pw B (num 8)) hN)
  have hWide : Γ ⊢[PRAAx] le (pw A k) (pw N a * pw B k) :=
    le_congr (pw_pow A (num 8) a)
      ((pw_mul_bases N (pw B (num 8)) a).eqTrans (congrMul (.eqRefl _) (pw_pow B (num 8) a)))
      (pw_le_pw a h0)
  have eA : Γ ⊢[PRAAx] pw A k ≐ pw A b * pw A r :=
    (congrAp2 powF (eq_add_of_le hab) (.eqRefl A)).eqTrans (pw_add A b r)
  have eB : Γ ⊢[PRAAx] pw B k ≐ pw B b * pw B r :=
    (congrAp2 powF (eq_add_of_le hab) (.eqRefl B)).eqTrans (pw_add B b r)
  have hBA : Γ ⊢[PRAAx] le B A := le_of_eq_add (d := one) (by dsimp only [A, B]; ipra_ring)
  have hCross : Γ ⊢[PRAAx] le (pw B k * pw A b) (pw B b * pw A k) :=
    le_congr
      ((show Γ ⊢[PRAAx] (pw A b * pw B b) * pw B r ≐ (pw B b * pw B r) * pw A b by ipra_ring).eqTrans
        (congrMul eB.eqSymm (.eqRefl _)))
      ((show Γ ⊢[PRAAx] (pw A b * pw B b) * pw A r ≐ pw B b * (pw A b * pw A r) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) eA.eqSymm))
      (mul_le_mul_left (pw A b * pw B b) (pw_le_pw r hBA))
  have hB : Γ ⊢[PRAAx] le one B := le_of_eq_add (d := num 14) (by dsimp only [B]; ipra_ring)
  exact mul_le_cancel_at (Common.pos_of_one_le (pw_one_le hB k))
    (le_trans hCross (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (pw B b) hWide)))

/-- The literal real weight is at most 15/16 throughout the report's
one-eighth guard and at every potentially active prime. -/
theorem weight_report_reserve (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (num 8*a))
    (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] bounded (weight K a b N) (num 15) (num 16) := by
  let w := rootWeight K a b N
  let U := unit K
  let A : PTm n := num 16
  let B : PTm n := num 15
  have initial := mul_le_mul_left (pw w b) (power_reserve N a b hN hab)
  have raised : Γ ⊢[PRAAx] le (pw (A*w) b) (pw (B*U) b) := by
    apply le_congr (pw_mul_bases A w b).eqSymm (pw_mul_bases B U b).eqSymm
    refine le_trans (le_congr (mul_comm _ _)
      (show Γ ⊢[PRAAx] pw w b * (pw N a * pw B b) ≐ pw B b * (pw w b * pw N a) by ipra_ring)
      initial) ?_
    apply mul_le_mul_left (pw B b)
    exact le_congr (.eqRefl _) (pw_pow two K b).eqSymm (rw_spec_le K a b N hb)
  have bSucc := Common.pos_of_one_le hb
  have cleared := PowerCleared.pw_le_cancel
    (le_congr (congrAp2 powF bSucc (.eqRefl _)) (congrAp2 powF bSucc (.eqRefl _)) raised)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive K)
    (le_of_eq_add (d := num 15) (by ipra_ring)) (le_congr (mul_comm _ _) (.eqRefl _) cleared)
    (weight_bound K a b N)

/-- The actual scheduled phase-bearing weight has an explicit strict
unit reserve at precision at least six. -/
theorem weighted_phase_report_reserve (K p a b tpos tneg den N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (num 8*a))
    (hN : Γ ⊢[PRAAx] le two N) (hden : Γ ⊢[PRAAx] le one den)
    (hp : Γ ⊢[PRAAx] le (num 6) p) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 31) (num 32) := by
  let V := unit p
  have htwo : Γ ⊢[PRAAx] le one two := le_succ_self one
  have hu : Γ ⊢[PRAAx] le (num 64) V :=
    le_congr (pw_numeral 2 6) (.eqRefl _) (pw_le_pw_exp htwo hp)
  have ha : Γ ⊢[PRAAx] le one (num 16) :=
    le_of_eq_add (d := num 15) (by ipra_ring)
  have hb' : Γ ⊢[PRAAx] le one (num 32) :=
    le_of_eq_add (d := num 31) (by ipra_ring)
  have hPhase := ComplexPhaseMagnitude.sample_bound p N tpos tneg den
    (.andI (le_trans htwo hN) hden)
  have hBound := bounded_product _ _ _ _ _ _ ha (unit_positive p)
    (weight_report_reserve K a b N hb hab hN) hPhase
  apply bounded_radius_mono _ _ _ _ _ (positive_product _ _ ha (unit_positive p)) hb' _ hBound
  have pay : Γ ⊢[PRAAx] le (num 960) (num 16*V) :=
    le_trans (le_of_eq_add (d := num 64) (show Γ ⊢[PRAAx] num 16*num 64 ≐ num 960+num 64 by ipra_ring))
      (mul_le_mul_left (num 16) hu)
  exact le_congr
    (show Γ ⊢[PRAAx] num 480*V+num 960 ≐ (num 15*(V+two))*num 32 by ipra_ring)
    (show Γ ⊢[PRAAx] num 480*V+num 16*V ≐ num 31*(num 16*V) by ipra_ring)
    (add_le_add₂ (le_refl _) pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawEulerSampleReserve
