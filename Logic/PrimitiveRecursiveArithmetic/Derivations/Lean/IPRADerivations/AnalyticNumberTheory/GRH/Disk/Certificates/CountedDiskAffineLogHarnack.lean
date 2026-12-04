import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorHarnack
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogFold

/-! # A finite Harnack estimate for the original affine product log sample -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineLogHarnack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMetric (bounded distanceBounded)
open RationalArithmetic (add multiply)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalAlgebra (add_congr add_associative multiply_add)
open RationalValueBounds (radius radius_congr upper_of_radius)
open RationalConvexEndpointBudget (order_of_upper)
open GaussianRationalSyntheticBounds (add_monotone)
open CountedDiskMercatorSchedule (slopes denominator outsideRoots)
open CountedDiskMercatorNormalization (affineProduct)
open CountedDiskMercatorLogCell (realTwice)
open CountedDiskMercatorLogFold (factorPrecision paid_original_log_series)
open CountedDiskMercatorRadialBudget (observationStage)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorSum (seriesSum)
open CountedDiskMercatorHarnack (lowerValue error)
open CountedDiskPoissonKernelMean (query query_bound meanDepth meanOrbitPrecision)
open CountedDiskPoissonGeometricError (samples sampleCount)
open CountedDiskPoissonComparison (circleBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two independent precisions serve the circular Harnack comparison
and the sum of the radial logarithm errors, respectively. -/
def logPrecision (N k : PTm n) : PTm n :=
  CountedDiskMercatorSum.precision N (k+num 4)

def logDegree (N D k : PTm n) : PTm n :=
  CountedDiskMercatorCell.degree D (factorPrecision N (logPrecision N k))

def baseDegree (N D k : PTm n) : PTm n := CountedDiskMercatorSum.degree N D (k+num 4)

def surplus (N D k : PTm n) : PTm n := monus (logDegree N D k) (baseDegree N D k)

def logStage (N D k : PTm n) : PTm n := observationStage D (factorPrecision N (logPrecision N k))

ipra_subst logPrecision [CountedDiskMercatorSum.subst_precision]
ipra_subst logDegree [CountedDiskMercatorCell.subst_degree, CountedDiskMercatorLogFold.subst_factorPrecision]
ipra_subst baseDegree [CountedDiskMercatorSum.subst_degree]
ipra_subst surplus
ipra_subst logStage [CountedDiskMercatorRadialBudget.subst_observationStage, CountedDiskMercatorLogFold.subst_factorPrecision]

theorem degree_alignment (N D k : PTm n) :
    Γ ⊢[PRAAx] baseDegree N D k+surplus N D k ≐ logDegree N D k := by
  let J := logPrecision N k
  let K := factorPrecision N J
  have h : Γ ⊢[PRAAx] le J K := le_add_right _ _
  have h' : Γ ⊢[PRAAx] le J (D+K) := le_trans h (le_add_left _ _)
  have hpow : Γ ⊢[PRAAx] le (pw two J) (pw two (D+K)) := pw_le_pw_exp (Common.one_le_succ one) h'
  have hdegree : Γ ⊢[PRAAx] le (baseDegree N D k) (logDegree N D k) :=
    mul_le_mul_left D hpow
  exact (eq_add_of_le hdegree).eqSymm

/-- The circular upper bound is on the actual factor degree used by the
scalar logarithm comparison. Its orbit is that of the counted Harnack proof. -/
def boundaryCap (R U k C : PTm n) : Fm PTm n :=
  let S := slopes R U
  let N := length R+length U
  let D := denominator U
  let d := baseDegree N D k
  let P := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision P d (k+num 4)
  let a := meanDepth d p
  let T := meanOrbitPrecision d p
  circleBound S N (logDegree N D k) (samples a T) (sampleCount a) C

def twice (q : PTm n) : PTm n := multiply (fraction two one) q

def totalError (C N k : PTm n) : PTm n :=
  add (fraction one (unit (logPrecision N k))) (twice (error C (unit k)))

theorem real_twice_at (z : PTm n) :
    Γ ⊢[PRAAx] fstT (realTwice z) ≐ twice (fstT z) := by
  let c := fraction (two : PTm n) one
  let x := fstT z
  have h : Γ ⊢[PRAAx] realTwice z ≐ RationalGaussianEmbedding.embed (multiply c x) :=
    (RationalGaussianEmbedding.embed_multiply c x).eqSymm
  have read : Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (multiply c x)) ≐
      RationalArithmetic.recode (multiply c x) := fst_pair _ _
  exact (congrFst h).eqTrans (read.eqTrans
    (RationalNormalForm.normalize_fixed_point _ (RationalArithmetic.multiply_guard _ _)))

/-- A finite lower order on the real Mercator value survives the doubled
projection and the error in the original scalar logarithm observation. -/
theorem transfer_lower (L e t u V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rationalLE L (add (fstT t) e))
    (hlog : Γ ⊢[PRAAx] distanceBounded u (realTwice t) one V) :
    Γ ⊢[PRAAx] rationalLE (twice L) (add (fstT u) (add (fraction one V) (twice e))) := by
  let c := fraction (two : PTm n) one
  have sign_c : Γ ⊢[PRAAx] sign c :=
    GaussianRationalL1.nonnegative_of_representation _ _ _ (le_refl one) (fraction_represents _ _ (le_refl one))
  have h₁ : Γ ⊢[PRAAx] rationalLE (twice L) (add (twice (fstT t)) (twice e)) :=
    rationalLE_congr (.eqRefl _) (multiply_add c _ _) (RationalArithmetic.multiply_monotone c _ _ sign_c h)
  have r := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance (realTwice t) u one V hV
    (GaussianRationalDistanceOrder.distance_symmetric u (realTwice t) one V hV hlog)
  have r' := radius_congr (real_twice_at t) (.eqRefl _) (.eqRefl _) (.eqRefl _) r
  have h₂ := order_of_upper _ _ _ _ hV (upper_of_radius _ _ _ _ r')
  exact transitive h₁ (rationalLE_congr (.eqRefl _) (add_associative _ _ _)
    (add_monotone _ _ _ _ h₂ (reflexive (twice e))))

/-- The original squared-norm logarithm of the actual counted affine
product inherits the finite Harnack lower bound at its computed stage. -/
theorem original_log_lower (R U k v C : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C) (hC : Γ ⊢[PRAAx] sign C)
    (hcircle : Γ ⊢[PRAAx] boundaryCap R U k C) :
    let N := length R+length U
    let D := denominator U
    let y := logSample (logStage N D k) (affineProduct R U (query v))
    Γ ⊢[PRAAx] rationalLE (twice (lowerValue C)) (add (fstT y) (totalError C N k)) := by
  let S := slopes R U
  let N := length R+length U
  let D := denominator U
  let d := baseDegree N D k
  let P := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision P d (k+num 4)
  let a := meanDepth d p
  let T := meanOrbitPrecision d p
  let e := surplus N D k
  let z := query v
  let y := logSample (logStage N D k) (affineProduct R U z)
  have align := degree_alignment (Γ := Γ) N D k
  have hcap : Γ ⊢[PRAAx] circleBound S N (d+e) (samples a T) (sampleCount a) C := by
    have subst := Prf.eqSubst (Ax := PRAAx) (Γ := Γ)
      (circleBound (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6)
      (σ := ![S,N,logDegree N D k,samples a T,sampleCount a,C])
      (σ' := ![S,N,d+e,samples a T,sampleCount a,C])
      (fun i => by fin_cases i <;> first | exact align.eqSymm | exact .eqRefl _)
    have read : Γ ⊢[PRAAx] circleBound S N (logDegree N D k) (samples a T) (sampleCount a) C := hcircle
    simpa using subst (by simpa using read)
  have lower := CountedDiskMercatorHarnack.original_lower R U k e v C hR hU hv hc hC hcap
  have at_query : Γ ⊢[PRAAx] seriesSum S N (d+e) z ≐ seriesSum S N (logDegree N D k) z := by
    ipra_congr (seriesSum (var 0) (var 1) (var 2) (var 3) : PTm 4) with
      [.eqRefl S, .eqRefl N, align, .eqRefl z]
  have lower' := rationalLE_congr (.eqRefl _) (add_congr (congrFst at_query) (.eqRefl _)) lower
  have log := paid_original_log_series R U (logPrecision N k) z hR hU (query_bound v hv)
  exact transfer_lower _ _ (seriesSum S N (logDegree N D k) z) y _ (unit_positive _) lower' log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineLogHarnack
