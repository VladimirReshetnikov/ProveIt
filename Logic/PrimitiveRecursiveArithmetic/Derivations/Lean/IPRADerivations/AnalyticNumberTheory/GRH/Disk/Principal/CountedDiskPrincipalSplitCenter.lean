import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawRightStripReport
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative

/-! The original Re = 2 column supplies a success tag and an absolute
center lower bound for the counted principal returned reference. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSplitCenter

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage source_value reference vertex_gap)
open CountedDiskPrincipalTaylorChart (chartTable vertexCenter vertexQuery vertex_query_center vertex_value)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qzero positive_product)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTaylorSplitCore (failure_evaluation returned_status status_cases)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRawRightStripReport (original_precision scorer_uniform_lower)
open PrincipalRightGridFormula (denominatorT denominator_positive denominator_le_of_active firstT)
open PrincipalTaylorActiveAgreement (sample scorer_vertex)
open PrincipalTaylorCommonCutoff (report_integral_radius)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source source_length status)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem center_guards (q L H D : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    let S := denominatorT q L H D
    Γ ⊢[PRAAx] le (firstT q L H D) (two*S) ⋏ le (two*S) (num 4*S) := by
  let S := denominatorT q L H D
  have cap : Γ ⊢[PRAAx] le (num 8*L+one) (num 16*L) := by
    ipra_le 8*sl hL + 7*sl (zero_le one)
  have first : Γ ⊢[PRAAx] le (firstT q L H D) S := mul_le_mul_left _ cap
  have next : Γ ⊢[PRAAx] le S (two*S) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right S Common.one_le_two)
  exact .andI (le_trans first next) (le_of_eq_add (d := two*S) (by ipra_ring))

private theorem lower_of_center_error (r v E D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le E D) (hlo : Γ ⊢[PRAAx] lower r two (num 16))
    (herr : Γ ⊢[PRAAx] distanceBounded r v E (num 16*D)) :
    Γ ⊢[PRAAx] lower v one (num 16) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hT := positive_product (num 16) D h16 hD
  have compare : Γ ⊢[PRAAx] le (E*num 16) (one*(num 16*D)) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left (num 16) hE)
  have error := distance_radius_mono _ _ _ _ _ _ hT h16 compare herr
  have first : Γ ⊢[PRAAx] lower r (one+one) (num 16) :=
    lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) hlo
  exact lower_after_error r v one one (num 16) (le_refl one) h16 first error

theorem stored_center_lower (q J L j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] lower (principalValue q J (prescribedStage q J L) (vertexCenter J S H j)) one (num 16)) := by
  intro H D S hj
  let i := two*S
  let z := vertexCenter J S H j
  let raw := sample q J L i S j (S*H) S z
  let stored := principalValue q J (prescribedStage q J L) z
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have h7 : Γ ⊢[PRAAx] le (num 7) D :=
    le_trans (le_of_eq_add (d := num 5) (by ipra_ring)) (original_precision q J L hq).andE₂
  have g := center_guards q L H D (le_trans (Common.one_le_succ (num 7)) hL)
  exact lower_of_center_error raw stored (num 7) D hD h7
    (scorer_uniform_lower q J L i j hq hL (le_refl _))
    (scorer_vertex q J L i j hq hL g.andE₁ g.andE₂ hj)

/-- The existing splitter succeeds when run at the input whose source
is the original scored principal polynomial. -/
theorem report_split_success (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let z := vertexCenter J S H zero
  let t := reportSplitStage q J L
  let B := source q J (succ t)
  let n₀ := horizon q J (succ t)
  have low : Γ ⊢[PRAAx] lower (evaluate B z) one (num 16) :=
    lower_congr (source_value q J L z).eqSymm (.eqRefl _) (.eqRefl _)
      (stored_center_lower q J L zero hq hL (zero_le _))
  have pos := norm_positive _ one (num 16) (le_refl one) (Common.one_le_succ (num 15)) low
  have nonzero := nonzero_of_norm_positive _ pos
  have good : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status B n₀ ≐ one := by
    refine (status_cases B n₀).orE ?_ Prf.hyp0
    exact .botE _ (.impE nonzero.wk (failure_evaluation B n₀ z (source_length q J (succ t)).wk Prf.hyp0))
  exact (returned_status B n₀ (splitStage q J t)).eqTrans good

/-- The counted reference has a uniform one-sixteenth lower bound
at its true center for every original report ordinate. -/
theorem reference_center_lower (q J L j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] lower (evaluate (reference q J (reportSplitStage q J L) (vertexCenter J S H j)) qzero) one (num 16)) := by
  intro H D S hj
  let i := two*S
  let z := vertexCenter J S H j
  let w := vertexQuery S i
  let k := prescribedStage q J L
  let t := reportSplitStage q J L
  let P := reference q J t z
  let V := chartTable q J k z
  let raw := sample q J L i S j (S*H) S z
  let stored := principalValue q J k z
  have hL1 := le_trans (Common.one_le_succ (num 7)) hL
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hS := denominator_positive q L H D hq hL1 hD
  have h9 : Γ ⊢[PRAAx] le (num 7+two) D :=
    le_trans (le_of_eq_add (d := num 3) (by ipra_ring)) (original_precision q J L hq).andE₂
  have hT := positive_product (num 16) D (Common.one_le_succ (num 15)) hD
  have g := center_guards q L H D hL1
  have left : Γ ⊢[PRAAx] le S (num 32*i) := le_trans (denominator_le_of_active q L H D i g.andE₁)
    (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have row : Γ ⊢[PRAAx] two*H*S ≐ two*(H*S) := by ipra_ring
  have top := le_congr (.eqRefl j) row hj
  have inside := equivalent_inner_radius J z (centered_vertex_inner_disk J S H i j hS left g.andE₂ top (le_refl H))
  have hz := bounded_radius_mono_one (le_succ_self (anchor J)) (report_integral_radius J z inside)
  have gap := vertex_gap q J L S i j (report_split_success q J L hq hL) hS hz
  have back := vertex_value q J k S H i j hS
  have fromStored : Γ ⊢[PRAAx] distanceBounded stored (evaluate P w) two (num 16*D) :=
    distance_symmetric _ _ _ _ hT (distance_congr (.eqRefl _) back (.eqRefl _) (.eqRefl _) gap)
  have fromRaw := scorer_vertex q J L i j hq hL g.andE₁ g.andE₂ hj
  have error := distance_triangle_same raw stored (evaluate P w) (num 7) two (num 16*D) hT fromRaw fromStored
  have lower := lower_of_center_error raw (evaluate P w) (num 7+two) D hD h9
    (scorer_uniform_lower q J L i j hq hL (le_refl _)) error
  exact lower_congr (evaluate_congr (.eqRefl P) (vertex_query_center S hS)) (.eqRefl _) (.eqRefl _) lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSplitCenter
