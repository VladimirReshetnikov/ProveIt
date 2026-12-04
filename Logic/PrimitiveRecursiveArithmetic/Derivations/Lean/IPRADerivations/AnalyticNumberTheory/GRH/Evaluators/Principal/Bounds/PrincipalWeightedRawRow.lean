import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedRowBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound

/-! The original sampled weight and phase compare to the retained scalar
row using the weighted linear degree budget. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRawRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded)
open RawCharacterCommonTaylorRow (actual_mesh_later actual_terms_later meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterHarmonicExponentialReading (anchorTaylorRow weighted_phase_against_taylor_row_uniform)
open RawCharacterTaylorMeshRetiming (actualRowMesh actualRowDegree rowAt row_mesh_distance_at_radius)
open RawCharacterWeightedPhaseAgreement (displacement)
open RetainedExponentialFoldComparison (finiteWeight)
open PrincipalWeightedRowBudget (outer original_weighted_row_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem anchor_row_against_finite_weight (p j d t N A z B V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B V) j)
    (ht : Γ ⊢[PRAAx] le (observationClockAtRadius p B V (succ d)) t)
    (hNB : Γ ⊢[PRAAx] le N (unit B)) (hAR : Γ ⊢[PRAAx] le A (outer V))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer V) A) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow t N A z) (finiteWeight A j d z N) two (unit p) := by
  let v := meshPrecisionAtRadius p B V
  let m := actualRowMesh t N A z
  let W := actualRowDegree t N A z
  let C := monus W d
  have hold : Γ ⊢[PRAAx] le v m :=
    le_trans (le_trans (le_add_right v (succ d)) ht) (actual_mesh_later t N A z)
  have native := row_mesh_distance_at_radius v m j W N A z B V hN hz hold hnew
    (NonprincipalHarmonicLogDyadicBound.negative_log_bounded m N B hN hNB)
    (NonprincipalHarmonicLogDyadicBound.negative_log_bounded j N B hN hNB)
  have mesh : Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow t N A z) (finiteWeight A j W z N) one (unit p) :=
    distance_radius_mono _ _ _ _ one (unit p) (unit_positive v) (unit_positive p)
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (GaussianFastValueCut.query_budget (pw (num 3) (B*V)*(V*two)) p)) native
  have steps : Γ ⊢[PRAAx] le (succ d) (succ W) :=
    le_trans (le_trans (le_add_left (succ d) v) ht) (actual_terms_later t N A z)
  have hd : Γ ⊢[PRAAx] le d W :=
    (succ_monus_succ d W).eqSymm.eqTrans steps
  have termCount : Γ ⊢[PRAAx] succ W ≐ succ (d+C) := by ipra_congr (succ (var 0) : PTm 1) with [eq_add_of_le hd]
  have exactDegree : Γ ⊢[PRAAx] finiteWeight A j W z N ≐ finiteWeight A j (d+C) z N :=
    GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody termCount
        (.eqRefl _))
  have degree := distance_congr exactDegree.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (original_weighted_row_tail j A V d C z N B p hN hAR hz hNB h)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) mesh degree)

/-- A later common raw clock handles the actual phase, harmonic retiming
and the original retained degree on the same query. -/
theorem weighted_phase_against_finite_weight (p j d t K N A a b tpos tneg den B V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock t b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) V one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B V) j)
    (ht : Γ ⊢[PRAAx] le (observationClockAtRadius p B V (succ d)) t)
    (hNB : Γ ⊢[PRAAx] le N (unit B)) (hAR : Γ ⊢[PRAAx] le A (outer V))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer V) A) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (finiteWeight A j d (displacement A a b tpos tneg den) N) (num 15) (unit p) := by
  let z := displacement A a b tpos tneg den
  have later : Γ ⊢[PRAAx] le p t := le_trans (le_add_right p _)
    (le_trans (le_add_right (meshPrecisionAtRadius p B V) (succ d)) ht)
  have phase := distance_symmetric _ _ _ _ (unit_positive p)
    (RawCharacterPrecision.weighted_phase_later K p t a b tpos tneg den N hN later)
  have raw := distance_radius_mono_den (unit_positive p) (GaussianExponentialReference.unit_monotone later)
    (weighted_phase_against_taylor_row_uniform t K N A a b tpos tneg den hN hb hden hK)
  have tail := anchor_row_against_finite_weight p j d t N A z B V hN hz hnew ht hNB hAR h
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) phase
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) raw tail))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRawRow
