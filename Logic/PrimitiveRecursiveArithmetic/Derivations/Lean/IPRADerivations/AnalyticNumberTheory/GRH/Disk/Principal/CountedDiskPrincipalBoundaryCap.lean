import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter

/-! Transfer the upper bound on the original principal scorer
boundary through the actual tagged split and its reflected factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (remainder_boundary_bound)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer remainder_factorization)
open CountedDiskPrincipalBoundaryGeometry (chart_query_in_source)
open CountedDiskPrincipalSelectedFactors
  (selectedRoots outwardRoots outsidePolynomial selected_root_radii selected_factorization outside_length)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reference reference_value reportSplitStage source_value)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (majorantT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (evaluate canonical horner_canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRightGridFormula (denominatorT denominator_positive)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open PrincipalTaylorSplit (status)
open PrincipalTaylorSplitValueError (scheduled_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The split accuracy spends at most one unit of the original
boundary magnitude at the exact chart query. -/
theorem reference_cap (q J L S H j w M : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hM : let c := vertexCenter J S H j
      Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (chartPoint c w)) M one) :
    let c := vertexCenter J S H j
    Γ ⊢[PRAAx] bounded (evaluate (reference q J (reportSplitStage q J L) c) w) (one+M) one := by
  let t := reportSplitStage q J L
  let c := vertexCenter J S H j
  let z := chartPoint c w
  have h := scheduled_error q J t z hs (chart_query_in_source J S H j w hS hH hj hw)
  have e := distance_congr (source_value q J L z) (reference_value q J t c w hs).eqSymm
    (.eqRefl _) (.eqRefl _) h
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _)
      (distance_symmetric _ _ _ _ (unit_positive _) e)) hM

/-- The same estimate bounds the polynomial formed by reflecting the
actual selected factors on the exact unit circle. -/
theorem remainder_boundary_cap (q J L S H j w M : PTm n)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hc : Γ ⊢[PRAAx] canonical w)
    (hw : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one)
    (hM : let c := vertexCenter J S H j
      Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (chartPoint c w)) M one) :
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let R := selectedRoots q J t c
    let U := outwardRoots q J t c
    let C := outsidePolynomial q J t c
    Γ ⊢[PRAAx] bounded (evaluate (remainderBuffer C R (length U) (length R)) w) (one+M) one := by
  intro t c R U C
  let f := evaluate (reference q J t c) w
  let g := evaluate (remainderBuffer C R (length U) (length R)) w
  have hh := selected_root_radii (Γ := Γ) q J t c
  have wb := unit_bounded w hw
  have hf := remainder_factorization C R (length U) (length R) f w (outside_length q J t c) wb hh
    (selected_factorization q J t c w hs)
  exact remainder_boundary_bound R (length R) w f g (one+M) hc hw hh (horner_canonical _ _ _) hf
    (reference_cap q J L S H j w M hs hS hH hj wb hM)

/-- The counted grid's unchanged binary magnitude pays the original
integer bound used on the reflected boundary and at the center. -/
theorem report_cap_budget (q J : PTm n) :
    Γ ⊢[PRAAx] le (two*majorantT q (J+num 8)) (unit (majorantBits q J)) :=
  (binary_length_correct _).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalBoundaryCap
