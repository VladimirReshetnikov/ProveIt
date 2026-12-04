import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularMeanError
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskRationalOrbitRows
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalDyadicOrbit
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianInitialCoefficientBound

/-! # A computed rational circle schedule for the counted disk -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero canonical positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalReciprocal (power bounded_product bound_congr)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalClosedNormBall (closureDenominator)
open GaussianRationalDyadicOrbit (rotation rotation_unit degree_sum)
open GaussianBalancedRadiusSyntax (unit subst_unit unit_positive coefficient)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianInitialCoefficientBound (initialBound coefficient_bound)
open GaussianUniformFiniteSumBound (summandsBounded)
open CountedDiskBlaschkeCircularMean (circularMean)
open CountedDiskCircularPowerExpansion (weightedBody weightedData weighted_at momentSum)
open CountedDiskRationalOrbitRows (orbitRows orbit_row_sum orbit_entry_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleCount (d : PTm n) : PTm n := unit (succ (binaryLength d))
def momentNumerator (C d : PTm n) : PTm n :=
  initialBound C (succ d)*(num 8*unit (binaryLength d)*unit (binaryLength d)*unit (binaryLength d))
def demand (C d M : PTm n) : PTm n :=
  num 4*unit (binaryLength d)*unit (binaryLength d) + d*momentNumerator C d*closureDenominator (evaluate C qzero) M
def precision (C d M : PTm n) : PTm n := binaryLength (demand C d M)
def samples (C d M : PTm n) : PTm n :=
  orbitRows (rotation (binaryLength d) (precision C d M)) (sampleCount d)

ipra_subst sampleCount
ipra_subst momentNumerator
ipra_subst demand [closureDenominator, GaussianRationalL1.subst_rawDen,
  GaussianRationalHorner.subst_evaluate, GaussianRationalHorner.subst_qzero]
ipra_subst precision
ipra_subst samples

theorem sample_count_positive (d : PTm n) : Γ ⊢[PRAAx] le one (sampleCount d) :=
  unit_positive _

theorem sample_row_unit (C d M i : PTm n) (hi : Γ ⊢[PRAAx] lt i (sampleCount d)) :
    Γ ⊢[PRAAx] canonical (entry (samples C d M) i) ⋏ qnormSq (entry (samples C d M) i) ≐ fraction one one :=
  orbit_entry_unit _ _ _ hi (rotation_unit _ _)

private theorem degree_lt_samples (d : PTm n) : Γ ⊢[PRAAx] lt d (sampleCount d) := by
  let k := binaryLength d
  have a : Γ ⊢[PRAAx] le d (unit k) := (binary_length_correct d).andE₁
  have b : Γ ⊢[PRAAx] lt (unit k) (sampleCount d) :=
    le_congr (succ_eq_add_one (unit k)).eqSymm
      ((show Γ ⊢[PRAAx] unit k+unit k ≐ two*unit k by ipra_ring).eqTrans
        (GaussianDyadicOrbitIndices.size k).eqSymm)
      (Common.add_le_add (le_refl (unit k)) (unit_positive k))
  exact lt_of_le_of_lt a b

private theorem moment_caps (C d M j : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] bounded (inst2 weightedBody j (weightedData C d (samples C d M) (sampleCount d)))
      (momentNumerator C d) (unit (precision C d M)) := by
  let k := binaryLength d
  let T := precision C d M
  let z := rotation k T
  let m := sampleCount d
  let c := coefficient C d j
  have hi : Γ ⊢[PRAAx] lt (monus d j) (succ d) := Order.lt_succ_of_le (Common.monus_le_self d j)
  have cap : Γ ⊢[PRAAx] bounded c (initialBound C (succ d)) one :=
    GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound C (succ d) (monus d j) hi)
  have pay : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit T) :=
    le_trans (le_add_right _ _) (binary_length_correct (demand C d M)).andE₁
  have raw := degree_sum k T j hj (lt_of_le_of_lt hjd (degree_lt_samples d)) pay
  have sumCap : Γ ⊢[PRAAx] bounded (momentSum (samples C d M) m j)
      (num 8*unit k*unit k*unit k) (unit T) :=
    bound_congr (orbit_row_sum z m j).eqSymm (.eqRefl _) (.eqRefl _) raw
  have total := bounded_product _ _ _ one _ _ (le_refl one) (unit_positive T) cap sumCap
  exact bound_congr (weighted_at C d (samples C d M) m j).eqSymm (.eqRefl _) (one_mul _) total

/-- The moment budget of the computed dyadic rational circle is paid
for every polynomial code and its actual degree. -/
theorem paid_mean (C d M : PTm n) (hlen : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C qzero) (circularMean C (samples C d M) (sampleCount d))
      one (closureDenominator (evaluate C qzero) M) := by
  let T := precision C d M
  let m := sampleCount d
  let S := samples C d M
  let E := momentNumerator C d
  let D := unit T
  let K := closureDenominator (evaluate C qzero) M
  have hm := sample_count_positive (Γ := Γ) d
  have hD := unit_positive (Γ := Γ) T
  have hK : Γ ⊢[PRAAx] le one K := le_add_left _ _
  have caps : Γ ⊢[PRAAx] summandsBounded (shiftBody weightedBody) d (weightedData C d S m) E D := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
    let j : PTm (n+1) := succ (var 0)
    have h : Δ ⊢[PRAAx] le j (Syn.shift d) := Prf.hyp0
    have row := moment_caps (Γ := Δ) (Syn.shift C) (Syn.shift d) (Syn.shift M) j (Common.one_le_succ _) h
    simpa only [Δ, j, S, m, E, D, T, Syn.shift, subst_samples, subst_sampleCount, subst_precision,
      subst_unit, subst_momentNumerator, CountedDiskCircularPowerExpansion.subst_weightedData, inst2_shiftBody] using row
  have close := CountedDiskCircularMeanError.center_distance C d S m E D hlen hm hD caps
  have pay : Γ ⊢[PRAAx] le ((d*E)*K) D :=
    le_trans (le_add_left _ _) (binary_length_correct (demand C d M)).andE₁
  have hmul : Γ ⊢[PRAAx] le D (m*D) :=
    le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D hm)
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ (m*D) one K
    (positive_product _ _ hm hD) hK (le_congr (.eqRefl _) (one_mul (m*D)).eqSymm (le_trans pay hmul)) close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicMean
