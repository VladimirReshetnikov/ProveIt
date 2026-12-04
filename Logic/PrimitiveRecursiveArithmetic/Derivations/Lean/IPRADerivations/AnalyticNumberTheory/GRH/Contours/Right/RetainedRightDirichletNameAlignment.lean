import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightRawOrdinateRecoding
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedSchedule

/-! The Dirichlet factor at the refined right-edge cutoff and shared
clock approximates the original coarse raw name. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDirichletNameAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (inputPrecision stridedComparisonCost)
open RetainedEulerRectangularComparison (dirichletHead)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedRightRawOrdinateRecoding (raw_vertex_scaled)
open RetainedRightShortCutoffAlignment (short_prefix_as_dirichlet_head)
open RetainedRightStridedPrefixDifference (rawVertex right_vertex_source raw_at_short_vertex)
open RetainedRightStridedSchedule
  (cutoff cutoff_positive refinement mesh stage precision characterPrecision phase_guard character_guard height_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the same shared cutoff and clock as the finite Euler factor,
the refined Dirichlet head approximates the original coarse raw
sample at precision s with radius two dyadic units. -/
theorem scheduled_dirichlet_prefix_against_name (s q ordinal S H j L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hqL : Γ ⊢[PRAAx] le (GaussianRootSchedule.binaryLength q) L)
    (hHL : Γ ⊢[PRAAx] le (GaussianRootSchedule.binaryLength H) L)
    (hCost : Γ ⊢[PRAAx] le (stridedComparisonCost q H (num 16)) (unit L))
    (hL : Γ ⊢[PRAAx] le (s+num 32) L) :
    let M := cutoff q L
    let X := succ (pred M)
    let D := mesh S L
    let J := j*refinement L
    let p := precision L
    let c := characterPrecision L
    let K := cutoffClock X (inputPrecision (stage L) M) p J (D*H) D
    Γ ⊢[PRAAx] distanceBounded (dirichletHead q ordinal c K p J (D*H) D X)
      (rawVertex s q ordinal S H j) two (unit s) := by
  let M := cutoff q L
  let X := succ (pred M)
  let m := refinement L
  let D := mesh S L
  let J := j*m
  let u := stage L
  let p := precision L
  let c := characterPrecision L
  let P := inputPrecision u M
  let K := cutoffClock X P p J (D*H) D
  let C := stridedComparisonCost q H (num 16)
  have hp := phase_guard q L hqL
  have hm : Γ ⊢[PRAAx] le one m := unit_positive _
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hm
  have hJ : Γ ⊢[PRAAx] le J (two*(D*H)) :=
    le_congr (.eqRefl _) (by unfold D mesh; ipra_ring) (mul_le_mul_right m hj)
  have eqX : Γ ⊢[PRAAx] M ≐ X := Common.pos_of_one_le (cutoff_positive q L hq)
  have near := raw_at_short_vertex u u q ordinal c K p D H J hq hi hD hJ (le_refl u)
    (height_guard q H L hq hHL) (le_trans (add_le_add_right (num 526) hp) (character_guard L))
    (clock_accepts_floor X P p J (D*H) D) hp
  have index : Γ ⊢[PRAAx] dirichletHead q ordinal c K p J (D*H) D M ≐
      dirichletHead q ordinal c K p J (D*H) D X :=
    GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body eqX (.eqRefl _)
  have equal := (short_prefix_as_dirichlet_head M q ordinal c K p D H J hq hD).eqTrans index
  have recode := raw_vertex_scaled u q ordinal S H j m hq hS hm
  have same := distance_congr recode.eqSymm equal (.eqRefl _) (.eqRefl _) near
  have hsL : Γ ⊢[PRAAx] le s L := le_trans (le_add_right s (num 32)) hL
  have hLs : Γ ⊢[PRAAx] le L u := le_of_eq_add (d := num 7*L) (by unfold u stage; ipra_ring)
  have exponents : Γ ⊢[PRAAx] le (s+L) u :=
    le_trans (add_le_add_right L hsL) (le_of_eq_add (d := num 6*L) (by unfold u stage; ipra_ring))
  have budget : Γ ⊢[PRAAx] le (C*unit s) (one*unit u) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (le_congr (.eqRefl _) ((pw_add two s L).eqTrans (mul_comm _ _)).eqSymm
        (mul_le_mul_right (unit s) hCost)) (unit_monotone exponents))
  have hu := unit_positive (Γ := Γ) u
  have hs := unit_positive (Γ := Γ) s
  have first := distance_radius_mono _ _ _ _ one (unit s) hu hs budget
    (distance_symmetric _ _ _ _ hu same)
  have src := right_vertex_source q ordinal S H j hq hi hS hj
  have retime := RawCharacterStridedName.later_sample s u q ordinal (two*S) S j (S*H) S H (num 16)
    src (le_trans hsL hLs)
  have second : Γ ⊢[PRAAx] distanceBounded (rawVertex u q ordinal S H j) (rawVertex s q ordinal S H j)
      one (unit s) :=
    distance_congr (RawCharacterStridedName.sample_at u q ordinal (two*S) S j (S*H) S H (num 16)).eqSymm
      (RawCharacterStridedName.sample_at s q ordinal (two*S) S j (S*H) S H (num 16)).eqSymm
      (.eqRefl _) (.eqRefl _) retime
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hs first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightDirichletNameAlignment
