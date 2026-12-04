import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRemainderUpperTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorPhysicalQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskUnitCenteredMean

/-! # The literal returned principal remainder at the report scale -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActualRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qzero canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer denominatorBuffer remainder_factorization)
open CountedDiskBlaschkeCount (remainder_center_lower)
open CountedDiskPrincipalSelectedFactors
  (selectedRoots outwardRoots outsidePolynomial outside_length selected_root_radii outward_root_radii
    selected_factorization remainder_readback)
open CountedDiskPrincipalNormalizedRoots (packet chartLeading)
open CountedDiskPrincipalSplitCenter (reference_center_lower report_split_success)
open CountedDiskPrincipalSplitChart (reference reportSplitStage splitDegree)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_bound)
open CountedDiskRemainderNormMargin (normalization)
open CountedDiskPrincipalRemainderUpperTransfer (report_remainder_lower)
open CountedDiskMercatorPhysicalQuery (queryInput query_input_bound query_readback)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskUnitCenteredMean (center_upper)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT majorantT)
open PrincipalRightGridFormula (firstT denominatorT denominator_positive denominator_le_of_active)
open PrincipalTaylorPrescribedBudget (majorantBits)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open PrincipalTaylorActiveAgreement (sample)
open QuadraticRightBoxGrid (centeredVertex)
open CountedDiskPrincipalSelectedMargin (report_raw_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remainder (q J t c : PTm n) : PTm n :=
  let R := selectedRoots q J t c
  let U := outwardRoots q J t c
  remainderBuffer (outsidePolynomial q J t c) R (length U) (length R)

private theorem subst_split_degree {m : ℕ} (σ : Fin n → PTm m) (q J t : PTm n) :
    Syn.subst σ (splitDegree q J t) = splitDegree (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ t) := by
  simp only [splitDegree,GaussianTaylorSplitCore.subst_degree,PrincipalTaylorSplit.subst_source,
    QuadraticTaylorSplit.subst_horizon,PTm.subst_succ]

ipra_subst packet [CountedDiskPrincipalNormalizedRoots.subst_normalizedRoots,PrincipalTaylorSplit.subst_roots,
  subst_split_degree]
ipra_subst chartLeading [PrincipalTaylorSplit.subst_leading,GaussianRationalReciprocal.subst_power,
  CountedDiskPrincipalNormalizedRoots.subst_circleRadius,subst_split_degree]
ipra_subst selectedRoots [CountedDiskNormalizedRootPartition.subst_selected,subst_packet]
ipra_subst outwardRoots [CountedDiskNormalizedRootPartition.subst_outward,subst_packet]
ipra_subst outsidePolynomial [GaussianRationalCoefficientScaling.subst_scaled,
  GaussianRationalReconstruction.subst_reconstruct,CountedDiskPrincipalSelectedFactors.subst_reverse,
  subst_outwardRoots,subst_chartLeading]
ipra_subst remainder [CountedDiskBlaschkeRemainderPolynomial.subst_remainderBuffer,
  subst_outsidePolynomial,subst_selectedRoots,subst_outwardRoots]

theorem remainder_length (q J t c : PTm n) :
    Γ ⊢[PRAAx] length (remainder q J t c) ≐ succ (length (outwardRoots q J t c)+length (selectedRoots q J t c)) :=
  GaussianRationalPolynomialProduct.product_length _ _ _ _

/-- The exact original normalization, universally quantified over the active argument. -/
theorem normalized_remainder (q J t c : PTm n) :
    Γ ⊢[PRAAx] normalization (remainder q J t c) (selectedRoots q J t c) (outwardRoots q J t c) := by
  refine .allI ?_
  simpa only [remainder,Syn.shift,subst_remainder,subst_selectedRoots,subst_outwardRoots,subst_length,
    CountedDiskBlaschkeRemainderPolynomial.subst_remainderBuffer,subst_outsidePolynomial] using
    (remainder_readback (Γ := Γ.map Fm.shift) (Syn.shift q) (Syn.shift J) (Syn.shift t) (Syn.shift c) (var 0))

/-- The actual returned center margin survives reflection of the selected factors. -/
theorem remainder_at_center (q J L j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let S := denominatorT q L H (resolutionT q L H)
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] lower (evaluate (remainder q J (reportSplitStage q J L) (vertexCenter J S H j)) qzero)
      one (num 16)) := by
  intro H S hj
  let t := reportSplitStage q J L
  let c := vertexCenter J S H j
  let R := selectedRoots q J t c
  let U := outwardRoots q J t c
  let C := outsidePolynomial q J t c
  let f := evaluate (reference q J t c) qzero
  let g := evaluate (remainder q J t c) qzero
  have root := selected_root_radii (Γ := Γ) q J t c
  have bound : Γ ⊢[PRAAx] bounded qzero one one :=
    GaussianMonicResidualRadius.zero_bounded _ _ (le_refl one)
  have split := report_split_success q J L hq hL
  have read := remainder_factorization C R (length U) (length R) f qzero
    (outside_length q J t c) bound root (selected_factorization q J t c qzero split)
  exact remainder_center_lower R (length R) f g (num 16) root read (reference_center_lower q J L j hq hL hj)

/-- The original unit-circle cap suffices for the reflected lower margin at
any canonical active point of radius at most four fifths. -/
theorem actual_report_margin (q y L j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    let J := reportJT q y
    let H := J+num 8
    let S := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let G := remainder q J t c
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] unitCircleCap G (majorantT q H)) →
    (Γ ⊢[PRAAx] lower (evaluate G w) one (unit (num 13*majorantBits q J))) := by
  intro J H S t c G hj hcap
  let R := selectedRoots q J t c
  let U := outwardRoots q J t c
  let v := queryInput w
  have center := remainder_at_center q J L j hq hL hj
  have out := report_remainder_lower q y G (length U+length R) R U v hq hy
    (remainder_length q J t c) (selected_root_radii q J t c) (outward_root_radii q J t c)
    (query_input_bound w hb) (normalized_remainder q J t c) center hcap
  have ev : Γ ⊢[PRAAx] evaluate G (CountedDiskMercatorFactor.chartPoint (CountedDiskPoissonKernelMean.query v)) ≐
      evaluate G w := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl _,query_readback w hw]
  exact lower_congr ev (.eqRefl _) (.eqRefl _) out

/-- Feed the actual active vertex to the original raw margin receiver. -/
theorem actual_raw_margin (q N y i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let R := selectedRoots q J t c
    let G := remainder q J t c
    let M := majorantT q H
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) (vertexQuery S i) (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] unitCircleCap G M) →
    (Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S (centeredVertex J S H i j)) (num 23) (num 16*D)) := by
  intro J L H D S t c R G M hl hr hj hsep hcap
  have hL : Γ ⊢[PRAAx] le (num 8) L := report_length_paid N hN
  have hS : Γ ⊢[PRAAx] le one S :=
    denominator_positive q L H D hq (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have w : Γ ⊢[PRAAx] canonical (vertexQuery S i) := GaussianRationalHorner.qmul_canonical _ _
  have bw := vertex_query_bound S i hS (denominator_le_of_active q L H D i hl) hr
  have margin := actual_report_margin q y L j (vertexQuery S i) hq hy hL w bw hj hcap
  have budget := (GaussianRootSchedule.binary_length_correct (Γ := Γ) (two*M)).andE₁
  have atCenter := center_upper G _ M (remainder_length q J t c) hcap
  exact report_raw_margin q N y i j M hq hN hl hr hj hsep atCenter budget margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActualRemainder
