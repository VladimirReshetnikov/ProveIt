import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! One precision floor for the original principal slot at every vertex
of the retained report rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorVertexAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (bounded_sum_one)
open GeneratedVertexNormSamples (principalValue subst_principalValue vertexValues values_zero)
open PrincipalTaylorStageAgreement (observationStage later_observation)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (q J s H : PTm n) : PTm n := observationStage q J s H (num 4+H)

/-- Retiming the original principal slot past this common precision
floor changes its literal stored Gaussian value by at most `2⁻ˢ`. -/
theorem principal_slot (q J s S H i j k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (stage q J s H) k) :
    Γ ⊢[PRAAx] distanceBounded (entry (vertexValues q J k S H i j) zero)
      (entry (vertexValues q J (stage q J s H) S H i j) zero) one (unit s) := by
  let z := centeredQuery J i S j (S*H) S
  let w := centeredVertex J S H i j
  let y := S*H
  let v := ComplexPhase.numerator j y
  let u := RawCharacterNamedRationalPower.weightCoordinate i S
  have e := query_eq_vertex J S H i j hS
  have phase := vertex_ordinate_bound S H j hS hj
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate j y S)
    (GaussianRationalHorner.ofGaussian_canonical v S hS)
  have imag : Γ ⊢[PRAAx] bounded (ordinate j y S) H one :=
    GaussianRationalReciprocal.bound_congr cancel (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded u (num 4) one :=
    bounded_radius_mono u i S (num 4) one hS (le_refl _)
      (le_congr (Common.mul_one_right i).eqSymm (.eqRefl _) hr)
      (GaussianDominantPairAlgebra.radius_bounded i S hS)
  have coordinateBound : Γ ⊢[PRAAx] bounded (coordinate i S j y S) (num 4+H) one := bounded_sum_one real imag
  have hj' : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm _ _)) hj
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J w (centered_vertex_inner_disk J S H i j hS hl hr hj' hH))
  have close := later_observation q J s H (num 4+H) i S j y S k hq hS hS hl phase coordinateBound hz hk
  have read (t : PTm n) : Γ ⊢[PRAAx] principalValue q J t z ≐ entry (vertexValues q J t S H i j) zero := by
    have eq : Γ ⊢[PRAAx] principalValue q J t z ≐ principalValue q J t w := by
      ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_principalValue]
    exact eq.eqTrans (values_zero q J t w).eqSymm
  exact distance_congr (read k) (read (stage q J s H)) (.eqRefl _) (.eqRefl _) close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorVertexAgreement
