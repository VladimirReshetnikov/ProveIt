import IPRADerivations.AnalyticNumberTheory.GRH.RawCharacterTaylorMeshRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.RawCharacterPrecision
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialRationalRadiusTail

/-!
# A common mesh and term count for the original raw row

A computed later named observation pays both mesh retiming and the
requested finite term count. The remaining explicit factorial comparison
controls the discarded terms at the common harmonic sample.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCommonTaylorRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody factorial_positive)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open Products (fact)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterHarmonicExponentialReading
  (anchorClock exponentClock logClock radius anchorTaylorRow weighted_phase_against_taylor_row_uniform)
open RawCharacterNamedAnchorExponential (inversePower)
open RawCharacterTaylorMeshRetiming
  (rowInput row_input_bound rowAt meshPrecision actualRowMesh actualRowDegree inverse_power_bound row_mesh_distance
    row_input_bound_at_radius row_mesh_distance_at_radius)
open RawCharacterWeightedPhaseAgreement (displacement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonRow (j M N A z : PTm n) : PTm n :=
  qmul (inversePower A N) (scalarPrefix (rowInput j N z) M)

def observationClock (p B M : PTm n) : PTm n := meshPrecision p B+M

theorem observation_clock_later (p B M : PTm n) : Γ ⊢[PRAAx] le p (observationClock p B M) :=
  le_trans (le_add_right p _) (le_add_right (meshPrecision p B) M)

private theorem actual_mesh_later (s N A z : PTm n) : Γ ⊢[PRAAx] le s (actualRowMesh s N A z) := by
  let p := anchorClock s N A z
  let R := radius N z
  let x := GaussianRadiusExponentialName.inputPrecision R p
  have hp : Γ ⊢[PRAAx] le s p := le_add_right _ _
  have hx : Γ ⊢[PRAAx] le p x := le_trans (le_add_right p (num 4)) (le_add_right _ _)
  have hz : Γ ⊢[PRAAx] le x (logClock x N z) :=
    le_trans (le_add_right x _) (le_add_right (exponentClock x N z) _)
  exact le_trans hp (le_trans hx hz)

private theorem actual_terms_later (s N A z : PTm n) :
    Γ ⊢[PRAAx] le s (succ (actualRowDegree s N A z)) := by
  let p := anchorClock s N A z
  let R := radius N z
  have hp : Γ ⊢[PRAAx] le s p := le_add_right _ _
  have hlo : Γ ⊢[PRAAx] le p (GaussianRationalExponentialTail.cutoff R (p+num 4)) :=
    le_of_eq_add (d := R+R+R*(R+R)+num 8) (by unfold GaussianRationalExponentialTail.cutoff; ipra_ring)
  exact le_trans hp (le_congr (.eqRefl _) (GaussianRationalExponentialTail.last_successor R (p+num 4)).eqSymm hlo)

/-- The established exponential cutoff pays both factorial guards. -/
theorem factorial_guards_of_cutoff (p B M : PTm n) (hM : Γ ⊢[PRAAx] le (ExponentialTail.Nt B p) M) :
    Γ ⊢[PRAAx] le (two*B) (succ M) ⋏ le ((two*pw B M)*unit p) (fact M) := by
  have start : Γ ⊢[PRAAx] le (two*B) (ExponentialTail.Nt B p) :=
    le_congr (by ipra_ring) (.eqRefl _) (le_add_right (B+B) _)
  have cap := GaussianScalarExponentialProductTail.term_dyadic_bound B p M hM
  have prec : Γ ⊢[PRAAx] le (succ p) (p+num 4) :=
    le_of_eq_add (d := num 3) (by ipra_ring)
  have power := GaussianExponentialReference.unit_monotone prec
  have expand : Γ ⊢[PRAAx] unit (succ p)*pw B M ≐ (two*pw B M)*unit p :=
    (congrMul (pw_succ two p) (.eqRefl _)).eqTrans (by unfold unit; ipra_ring)
  exact .andI (le_trans (le_trans start hM) (le_succ_self M))
    (le_trans (le_congr expand (.eqRefl _) (mul_le_mul_right (pw B M) power)) cap)

private theorem common_degree_distance_of_input_bound (p j M L N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hInput : Γ ⊢[PRAAx] bounded (rowInput j N z) B one)
    (hML : Γ ⊢[PRAAx] le M L) (hTail : Γ ⊢[PRAAx] le (two*B) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (commonRow j L N A z) (commonRow j M N A z) one (unit p) := by
  let q := rowInput j N z
  let k := monus L M
  have tail := GaussianExponentialRationalRadiusTail.finite_remainder q B one M k
    (le_refl one) hInput
    (le_congr (.eqRefl _) (one_mul _).eqSymm hTail)
  have align : Γ ⊢[PRAAx] scalarPrefix q (M+k) ≐ scalarPrefix q L :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody (eq_add_of_le hML).eqSymm (.eqRefl q)
  have size : Γ ⊢[PRAAx] pw one M*fact M ≐ fact M :=
    (congrMul (pw_base_one M) (.eqRefl _)).eqTrans (one_mul _)
  have error := distance_congr align (.eqRefl _) (.eqRefl _) size tail
  have small := distance_radius_mono _ _ _ _ one (unit p) (factorial_positive M) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hBudget) error
  exact multiply_distance_bound _ _ _ _ _ (unit_positive p) (inverse_power_bound A N hN) small

theorem common_degree_distance (p j M L N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hML : Γ ⊢[PRAAx] le M L) (hTail : Γ ⊢[PRAAx] le (two*B) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (commonRow j L N A z) (commonRow j M N A z) one (unit p) :=
  common_degree_distance_of_input_bound p j M L N A z B hN (row_input_bound j N z B hz hj) hML hTail hBudget

theorem actual_row_against_common (p j M N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh (observationClock p B M) N A z) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*B) (succ M)) (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow (observationClock p B M) N A z)
      (commonRow j M N A z) two (unit p) := by
  let t := observationClock p B M
  let L := actualRowDegree t N A z
  have hp : Γ ⊢[PRAAx] le (meshPrecision p B) (actualRowMesh t N A z) :=
    le_trans (le_add_right (meshPrecision p B) M) (actual_mesh_later t N A z)
  have native := row_mesh_distance (meshPrecision p B) (actualRowMesh t N A z) j L N A z B hN hz hp hnew hold hj
  have mesh := distance_radius_mono _ _ _ _ one (unit p) (unit_positive _) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianFastValueCut.query_budget (pw (num 3) B*two) p)) native
  have degree := common_degree_distance p j M (succ L) N A z B hN hz hj
    (le_trans (le_add_left M (meshPrecision p B)) (actual_terms_later t N A z)) hTail hBudget
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) mesh degree)

theorem weighted_phase_against_common_row (p j M K N A a b tpos tneg den B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock (observationClock p B M) b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) one one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded
      (negativeLog (actualRowMesh (observationClock p B M) N A (displacement A a b tpos tneg den)) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*B) (succ M)) (hBudget : Γ ⊢[PRAAx] le ((two*pw B M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (commonRow j M N A (displacement A a b tpos tneg den)) (num 15) (unit p) := by
  let s := observationClock p B M
  let z := displacement A a b tpos tneg den
  have later := observation_clock_later (Γ := Γ) p B M
  have phase := distance_symmetric _ _ _ _ (unit_positive p)
    (RawCharacterPrecision.weighted_phase_later K p s a b tpos tneg den N hN later)
  have raw := distance_radius_mono_den (unit_positive p) (GaussianExponentialReference.unit_monotone later)
    (weighted_phase_against_taylor_row_uniform s K N A a b tpos tneg den hN hb hd hK)
  have tail := actual_row_against_common p j M N A z B hN hz hnew hold hj hTail hBudget
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) phase
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) raw tail))

/-- The harmonic mesh pays both the larger exponential radius and the
scale by which multiplication enlarges the input error. -/
def meshPrecisionAtRadius (p B L : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (pw (num 3) (B*L)*(L*two)) p

def observationClockAtRadius (p B L M : PTm n) : PTm n := meshPrecisionAtRadius p B L+M

ipra_subst meshPrecisionAtRadius [GaussianFastValueCut.subst_exponent,pw,subst_ap2,two]
ipra_subst observationClockAtRadius

private theorem actual_row_against_common_at_radius (p j M N A z B L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hz : Γ ⊢[PRAAx] bounded z L one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B L) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh (observationClockAtRadius p B L M) N A z) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*(B*L)) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw (B*L) M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow (observationClockAtRadius p B L M) N A z)
      (commonRow j M N A z) two (unit p) := by
  let v := meshPrecisionAtRadius p B L
  let t := observationClockAtRadius p B L M
  let W := actualRowDegree t N A z
  have hp : Γ ⊢[PRAAx] le v (actualRowMesh t N A z) :=
    le_trans (le_add_right v M) (actual_mesh_later t N A z)
  have native := row_mesh_distance_at_radius v (actualRowMesh t N A z) j W N A z B L hN hz hp hnew hold hj
  have price := GaussianFastValueCut.query_budget (Γ := Γ) (pw (num 3) (B*L)*(L*two)) p
  have mesh := distance_radius_mono _ _ _ _ one (unit p) (unit_positive v) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm price) native
  have degree := common_degree_distance_of_input_bound p j M (succ W) N A z (B*L) hN
    (row_input_bound_at_radius j N z B L hz hj)
    (le_trans (le_add_left M v) (actual_terms_later t N A z)) hTail hBudget
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) mesh degree)

/-- The literal raw sampling and common finite exponential row compare
on an arbitrary bounded disk at the radius-dependent harmonic clock. -/
theorem weighted_phase_against_common_row_at_radius (p j M K N A a b tpos tneg den B L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock (observationClockAtRadius p B L M) b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) L one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B L) j)
    (hold : Γ ⊢[PRAAx] bounded
      (negativeLog (actualRowMesh (observationClockAtRadius p B L M) N A (displacement A a b tpos tneg den)) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one)
    (hTail : Γ ⊢[PRAAx] le (two*(B*L)) (succ M))
    (hBudget : Γ ⊢[PRAAx] le ((two*pw (B*L) M)*unit p) (fact M)) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (commonRow j M N A (displacement A a b tpos tneg den)) (num 15) (unit p) := by
  let v := meshPrecisionAtRadius p B L
  let s := observationClockAtRadius p B L M
  let z := displacement A a b tpos tneg den
  have later : Γ ⊢[PRAAx] le p s := le_trans (le_add_right p _) (le_add_right v M)
  have phase := distance_symmetric _ _ _ _ (unit_positive p)
    (RawCharacterPrecision.weighted_phase_later K p s a b tpos tneg den N hN later)
  have raw := distance_radius_mono_den (unit_positive p) (GaussianExponentialReference.unit_monotone later)
    (weighted_phase_against_taylor_row_uniform s K N A a b tpos tneg den hN hb hd hK)
  have tail := actual_row_against_common_at_radius p j M N A z B L hN hz hnew hold hj hTail hBudget
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) phase
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) raw tail))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCommonTaylorRow
